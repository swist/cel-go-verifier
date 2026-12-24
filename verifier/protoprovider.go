package verifier

import (
	"cel.dev/cel-go/common/types"
	"google.golang.org/protobuf/reflect/protoreflect"
	"google.golang.org/protobuf/reflect/protoregistry"
)

// ProtoTypeProvider models the messages of proto files, and the files they import.
type ProtoTypeProvider struct {
	provider types.Provider
	names    []string
	msgs     map[string]protoreflect.MessageDescriptor
}

// NewProtoTypeProvider lists the messages of files and their imports, in
// declaration order. provider (e.g. env.CELTypeProvider()) supplies field types.
func NewProtoTypeProvider(provider types.Provider, files ...protoreflect.FileDescriptor) *ProtoTypeProvider {
	p := &ProtoTypeProvider{provider: provider, msgs: map[string]protoreflect.MessageDescriptor{}}
	seen := map[string]bool{}
	var visitFile func(protoreflect.FileDescriptor)
	var visitMsgs func(protoreflect.MessageDescriptors)
	visitMsgs = func(ms protoreflect.MessageDescriptors) {
		for i := 0; i < ms.Len(); i++ {
			m := ms.Get(i)
			if m.IsMapEntry() {
				continue
			}
			p.names = append(p.names, string(m.FullName()))
			p.msgs[string(m.FullName())] = m
			visitMsgs(m.Messages())
		}
	}
	visitFile = func(f protoreflect.FileDescriptor) {
		if seen[f.Path()] {
			return
		}
		seen[f.Path()] = true
		visitMsgs(f.Messages())
		imports := f.Imports()
		for i := 0; i < imports.Len(); i++ {
			visitFile(imports.Get(i).FileDescriptor)
		}
	}
	for _, f := range files {
		visitFile(f)
	}
	return p
}

// WithOrder overrides the order of the message types.
func (p *ProtoTypeProvider) WithOrder(names []string) *ProtoTypeProvider {
	q := *p
	q.names = names
	return &q
}

// StructTypeNames implements TypeProvider.
func (p *ProtoTypeProvider) StructTypeNames() []string { return p.names }

// MessageDescriptor implements ProtoTypes. Well-known types not among the
// files resolve through the global registry.
func (p *ProtoTypeProvider) MessageDescriptor(name string) (protoreflect.MessageDescriptor, bool) {
	if md, ok := p.msgs[name]; ok {
		return md, true
	}
	d, err := protoregistry.GlobalFiles.FindDescriptorByName(protoreflect.FullName(name))
	if err != nil {
		return nil, false
	}
	md, ok := d.(protoreflect.MessageDescriptor)
	return md, ok
}

// FieldType implements TypeProvider. Enum fields, and lists and maps of
// enums, have EnumType types.
func (p *ProtoTypeProvider) FieldType(message, field string) (FieldInfo, bool) {
	ft, ok := p.provider.FindStructFieldType(message, field)
	if !ok {
		return FieldInfo{}, false
	}
	fi := FieldInfo{Type: ft.Type}
	md, ok := p.MessageDescriptor(message)
	if !ok {
		return fi, true
	}
	fd := findFieldDescriptor(md, field)
	if fd == nil {
		return fi, true
	}
	fi.Proto = fd
	switch {
	case fd.IsMap():
		if v := fd.MapValue(); v.Kind() == protoreflect.EnumKind && ft.Type.Kind() == types.MapKind {
			fi.Type = types.NewMapType(mapKeyType(ft.Type), EnumType(string(v.Enum().FullName())))
		}
	case fd.Kind() == protoreflect.EnumKind && fd.IsList():
		if ft.Type.Kind() == types.ListKind {
			fi.Type = types.NewListType(EnumType(string(fd.Enum().FullName())))
		}
	case fd.Kind() == protoreflect.EnumKind && ft.Type.Kind() == types.IntKind:
		fi.Type = EnumType(string(fd.Enum().FullName()))
		fi.IsEnum = true
	}
	return fi, true
}

// findFieldDescriptor returns the field of md named key, by name, JSON name
// or as the full name of an extension, or nil.
func findFieldDescriptor(md protoreflect.MessageDescriptor, key string) protoreflect.FieldDescriptor {
	if fd := md.Fields().ByName(protoreflect.Name(key)); fd != nil {
		return fd
	}
	if fd := md.Fields().ByJSONName(key); fd != nil {
		return fd
	}
	xt, err := protoregistry.GlobalTypes.FindExtensionByName(protoreflect.FullName(key))
	if err != nil {
		return nil
	}
	if xd := xt.TypeDescriptor(); xd.ContainingMessage().FullName() == md.FullName() {
		return xd
	}
	return nil
}
