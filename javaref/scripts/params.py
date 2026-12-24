#!/usr/bin/env python3
"""Extracts the inline test parameters of cel-java's verifier tests.

Writes {method: [{"name": display name, "args": {...}}]} as JSON, for the
@TestParameter string arrays and @TestParameters YAML entries of the given
test class, so the Go mirrors run the same cases and find their goldens.

usage: params.py CelVerifierZ3ImplTest.java index.tsv > params.json

index.tsv maps golden names to test display names; SmtDump writes it when
run with -Dsmtdump.index=FILE. TestParameterInjector truncates and numbers
long display names, so the golden of each case comes from the index.
"""
import json
import re
import sys

import yaml


def java_string(s, i):
    """Parses the Java string literal at s[i] ('"'); returns (value, end)."""
    assert s[i] == '"'
    out, j = [], i + 1
    esc = {'n': '\n', 't': '\t', 'r': '\r', '"': '"', "'": "'", '\\': '\\', '0': '\0', 'b': '\b', 'f': '\f'}
    while s[j] != '"':
        if s[j] == '\\':
            j += 1
            if s[j] == 'u':
                out.append(chr(int(s[j + 1:j + 5], 16)))
                j += 5
                continue
            out.append(esc[s[j]])
        else:
            out.append(s[j])
        j += 1
    return ''.join(out), j + 1


def string_array(s, i):
    """Parses `{ "a" + "b", "c", }` at s[i] ('{'); returns (strings, end)."""
    assert s[i] == '{'
    items, cur, j = [], None, i + 1
    while True:
        while s[j] in ' \n\t+':
            j += 1
        if s[j:j + 2] == '//':
            j = s.index('\n', j)
            continue
        if s[j] == '"':
            v, j = java_string(s, j)
            cur = v if cur is None else cur + v
        elif s[j] == ',':
            items.append(cur)
            cur, j = None, j + 1
        elif s[j] == '}':
            if cur is not None:
                items.append(cur)
            return items, j + 1
        else:
            raise ValueError('unexpected %r at %d' % (s[j:j + 20], j))


def main():
    src = open(sys.argv[1]).read()
    out = {}
    for m in re.finditer(r'public void (\w+)\(', src):
        name = m.group(1)
        head = src[src.rfind('@Test', 0, m.start()):m.start()]
        params = src[m.end():src.index('{', src.index(')', m.end()) if '@TestParameter(' not in src[m.end():m.end() + 200] else m.end())]
        cases = []
        tp = re.search(r'@TestParameters\(\{', head)
        if tp:
            strs, _ = string_array(head, tp.end() - 1)
            for k, y in enumerate(strs, 1):
                cases.append({'name': '%d.%s' % (k, y), 'args': yaml.safe_load(y)})
        sp = re.match(r'\s*@TestParameter\(\{', src[m.end():])
        if sp:
            strs, _ = string_array(src, m.end() + sp.end() - 1)
            cases = [{'name': v, 'args': {'value': v}} for v in strs]
        if cases:
            out[name] = cases
    goldens = {}
    for line in open(sys.argv[2]):
        golden, raw = line.rstrip('\n').split('\t', 1)
        method = raw.split('.', 1)[1].split('[', 1)[0]
        goldens.setdefault(method, []).append(golden)
    for method, cases in out.items():
        names = goldens.get(method, [])
        if len(names) != len(cases):
            sys.stderr.write('%s: %d cases, %d goldens\n' % (method, len(cases), len(names)))
            continue
        for c, g in zip(cases, names):
            c['golden'] = g
    json.dump(out, sys.stdout, indent=1, sort_keys=True)
    sys.stdout.write('\n')


if __name__ == '__main__':
    main()
