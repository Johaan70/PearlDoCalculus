r"""Coverage of an export (unit V1 of phase V; docs/results.md, "External kernel check").

Usage: python3 -I verification/export_coverage.py <export.ndjson | -> <names-file>

Reads the NDJSON export written by lean4export (format 3.1.x), streaming, so a file of
several gigabytes is never held in memory. Rebuilds the name of every declaration in it
(axioms, definitions, theorems, opaques, quotient constants, inductive types, their
constructors and recursors), and checks that every name in the second column of
<names-file> (written by verification/ExportNames.lean) is among them. Prints the
exporter's metadata, the size, the declarations by kind and the axioms in the export.
Exit code 0 when every listed name is in the export, 1 otherwise.

This checks only that the export contains the declarations; whether they type-check is the
external kernel's job.
"""
import json
import sys


def main():
    src, names_file = sys.argv[1], sys.argv[2]
    listed = []
    with open(names_file, encoding='utf-8') as f:
        for line in f:
            line = line.rstrip('\n')
            if line:
                listed.append(line.split('\t')[1])
    names = {0: ''}
    declared = set()
    kinds = {}
    axioms = []
    meta = None
    nbytes = nlines = 0

    def add(kind, idx):
        kinds[kind] = kinds.get(kind, 0) + 1
        declared.add(names[idx])
        return names[idx]

    stream = sys.stdin.buffer if src == '-' else open(src, 'rb')
    for raw in stream:
        nbytes += len(raw)
        nlines += 1
        o = json.loads(raw)
        if 'in' in o:
            if 'str' in o:
                pre, comp = names[o['str']['pre']], o['str']['str']
            elif 'num' in o:
                pre, comp = names[o['num']['pre']], str(o['num']['i'])
            else:
                continue  # a level or an expression
            names[o['in']] = f'{pre}.{comp}' if pre else comp
        elif 'meta' in o:
            meta = o['meta']
        elif 'inductive' in o:
            v = o['inductive']
            for t in v['types']:
                add('inductive', t['name'])
            for c in v['ctors']:
                add('constructor', c['name'])
            for r in v['recs']:
                add('recursor', r['name'])
        else:
            for k in ('axiom', 'def', 'thm', 'opaque', 'quot'):
                if k in o:
                    n = add(k, o[k]['name'])
                    if k == 'axiom':
                        axioms.append(n)
    print('exporter:', json.dumps(meta))
    print(f'export: {nbytes} bytes, {nlines} lines, {len(declared)} declarations')
    print('by kind:', ', '.join(f'{k} {v}' for k, v in sorted(kinds.items())))
    print('axioms in the export:', ', '.join(sorted(axioms)) or 'none')
    missing = [n for n in listed if n not in declared]
    print(f'listed: {len(listed)}, in the export: {len(listed) - len(missing)}, '
          f'missing: {len(missing)}')
    for n in missing[:20]:
        print('  missing:', n)
    fmt = (meta or {}).get('format', {}).get('version', '')
    if not fmt.startswith('3.1.'):
        print('unexpected export format version:', fmt)
        return 1
    return 1 if missing else 0


if __name__ == '__main__':
    sys.exit(main())
