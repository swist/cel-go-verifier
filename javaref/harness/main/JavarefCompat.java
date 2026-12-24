package dev.cel.verifier;

import com.google.common.collect.ImmutableSet;
import com.google.protobuf.Descriptors.FileDescriptor;
import dev.cel.bundle.Cel;
import dev.cel.bundle.CelEnvironment.TypeDecl;
import dev.cel.common.CelDescriptorUtil;
import dev.cel.common.internal.CelDescriptorPool;
import dev.cel.common.internal.DefaultDescriptorPool;
import java.lang.reflect.Field;
import java.lang.reflect.Method;
import java.util.function.Supplier;

/**
 * Stand-ins for cel-java APIs newer than the published dev.cel jars the reference build uses.
 * Not part of the upstream verifier: javaref/scripts/patch.py rewrites calls to use these.
 */
public final class JavarefCompat {
  private JavarefCompat() {}

  /** {@code Cel.getDescriptorPool()}: the pool of the checker's registered file descriptors. */
  public static CelDescriptorPool descriptorPool(Cel cel) {
    try {
      Object compiler = ((Supplier<?>) asGuava(field(cel, "compiler"))).get();
      Object checker = field(compiler, "checker");
      @SuppressWarnings("unchecked")
      ImmutableSet<FileDescriptor> files =
          (ImmutableSet<FileDescriptor>) field(checker, "fileDescriptors");
      return DefaultDescriptorPool.create(CelDescriptorUtil.getAllDescriptorsFromFileDescriptor(files));
    } catch (ReflectiveOperationException e) {
      throw new LinkageError("javaref: cannot read the checker's descriptors", e);
    }
  }

  /** {@code CelEnvironment.TypeDecl.parse}, which is package-private in the published jars. */
  public static TypeDecl parseTypeDecl(String spec) {
    try {
      Method m = TypeDecl.class.getDeclaredMethod("parse", String.class);
      m.setAccessible(true);
      return (TypeDecl) m.invoke(null, spec);
    } catch (java.lang.reflect.InvocationTargetException e) {
      if (e.getCause() instanceof RuntimeException) {
        throw (RuntimeException) e.getCause();
      }
      throw new LinkageError("javaref: TypeDecl.parse failed", e);
    } catch (ReflectiveOperationException e) {
      throw new LinkageError("javaref: TypeDecl.parse unavailable", e);
    }
  }

  private static Supplier<?> asGuava(Object o) {
    com.google.common.base.Supplier<?> s = (com.google.common.base.Supplier<?>) o;
    return s::get;
  }

  private static Object field(Object o, String name) throws ReflectiveOperationException {
    for (Class<?> c = o.getClass(); c != null; c = c.getSuperclass()) {
      try {
        Field f = c.getDeclaredField(name);
        f.setAccessible(true);
        return f.get(o);
      } catch (NoSuchFieldException e) {
        // keep looking
      }
    }
    throw new NoSuchFieldException(o.getClass() + "." + name);
  }
}
