r"""Coverage of an export (unit V1 of phase V; docs/results.md, "External kernel check with
nanoda").

Usage: python3 -I verification/export_coverage.py <export.ndjson | -> <names-file> <deps-file>

Reads the NDJSON export written by lean4export (format 3.1.x), streaming, so a large file
is never held in memory. Rebuilds the name of every declaration in it (axioms,
definitions, theorems, opaques, quotient constants, inductive types, their constructors
and recursors), and checks:
* that every name in the second column of <names-file> (the library's constants, written
  by verification/ExportNames.lean) is in the export;
* that every name in the first column of <deps-file> (their dependency closure, with the
  package that declares each) is in the export, and prints how many come from each
  package (Init, Lean, Mathlib, PearlDoCalculus, ...);
* that the export has no definition marked unsafe or partial, which nanoda refuses;
* that the format version is 3.1.x.
Prints the exporter's metadata, the size, the declarations by kind and the axioms in the
export, and the number of kernel additions that a replay makes (unit V1b: Lean4Lean counts
one per addition, an inductive block with its constructors and recursors once, and the
quotient constants once). Exit code 0 when every check passes, 1 otherwise.

This checks only that the export contains the declarations; whether they type-check is the
external kernel's job.
"""
import json
import sys


def read_rows(path):
    out = []
    with open(path, encoding='utf-8') as f:
        for line in f:
            line = line.rstrip('\n')
            if line:
                out.append(line.split('\t'))
    return out


def main():
    src, names_file, deps_file = sys.argv[1], sys.argv[2], sys.argv[3]
    listed = [r[1] for r in read_rows(names_file)]
    deps = [(r[0], r[1]) for r in read_rows(deps_file)]
    names = {0: ''}
    declared = set()
    kinds = {}
    blocks = 0
    axioms = []
    not_safe = []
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
            blocks += 1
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
                    if o[k].get('isUnsafe') or o[k].get('safety', 'safe') != 'safe':
                        not_safe.append(n)
    ok = True
    print('exporter:', json.dumps(meta))
    print(f'export: {nbytes} bytes ({nbytes / 2**20:.1f} MiB), {nlines} lines, '
          f'{len(declared)} declarations')
    print('by kind:', ', '.join(f'{k} {v}' for k, v in sorted(kinds.items())))
    print('axioms in the export:', ', '.join(sorted(axioms)) or 'none')
    adds = sum(kinds.get(k, 0) for k in ('axiom', 'def', 'thm', 'opaque'))
    adds += blocks + (1 if kinds.get('quot') else 0)
    print(f'kernel additions: {adds} ({blocks} inductive blocks)')
    missing = [n for n in listed if n not in declared]
    print(f'library constants listed: {len(listed)}, in the export: '
          f'{len(listed) - len(missing)}, missing: {len(missing)}')
    for n in missing[:20]:
        print('  missing:', n)
    ok = ok and not missing
    per, per_in, dmiss = {}, {}, []
    for n, p in deps:
        per[p] = per.get(p, 0) + 1
        if n in declared:
            per_in[p] = per_in.get(p, 0) + 1
        else:
            dmiss.append(n)
    print(f'dependency closure: {len(deps)} constants, in the export: '
          f'{len(deps) - len(dmiss)}, missing: {len(dmiss)}')
    print('  by package (in the export / in the closure):',
          ', '.join(f'{p} {per_in.get(p, 0)}/{k}' for p, k in sorted(per.items())))
    for n in dmiss[:20]:
        print('  missing dependency:', n)
    ok = ok and not dmiss
    extra = len(declared) - len(deps)
    print(f'declarations in the export but not in the closure: {extra}')
    if not_safe:
        print(f'definitions marked unsafe or partial: {len(not_safe)}, e.g. {not_safe[:5]}')
        ok = False
    fmt = (meta or {}).get('format', {}).get('version', '')
    if not fmt.startswith('3.1.'):
        print('unexpected export format version:', fmt)
        ok = False
    print('COVERAGE OK' if ok else 'COVERAGE FAILED')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
