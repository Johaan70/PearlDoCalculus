r"""A negative control for the kernel checks of phase V (docs/results.md, "Third independent
kernel check with Gruszka").

Usage: python3 -I verification/tamper_export.py <export.ndjson> <names-file> <out.ndjson> [NAME]

Copies a lean4export ndjson export, replacing the proof (the `value` field) of the library
theorem NAME (by default the library's last theorem in file order) by the proof of the
nearest earlier library theorem with a different statement (a different `type`
expression). An export defines every expression before its
use, so the proof of the earlier theorem is already defined there. The copy is then
ill-typed at NAME, and a kernel that checks proofs must reject it there. Prints
the two names and, on its last line, `first tampered: NAME`. Exits with status 1, writing
nothing useful, if it cannot find two such theorems.

It reads the export twice, holding only the names and the theorem records in memory.
"""
import json
import sys


def read_listed(path):
    listed = set()
    with open(path, encoding='utf-8') as f:
        for line in f:
            parts = line.rstrip('\n').split('\t')
            if len(parts) >= 2:
                listed.add(parts[1])
    return listed


def main():
    src, names_file, out = sys.argv[1], sys.argv[2], sys.argv[3]
    target = sys.argv[4] if len(sys.argv) > 4 else None
    listed = read_listed(names_file)
    names = {0: ''}
    thms = []  # (line number, name, type, value) of the library's theorems
    with open(src, 'rb') as f:
        for i, raw in enumerate(f):
            o = json.loads(raw)
            if 'in' in o:
                if 'str' in o:
                    pre, comp = names[o['str']['pre']], o['str']['str']
                elif 'num' in o:
                    pre, comp = names[o['num']['pre']], str(o['num']['i'])
                else:
                    continue
                names[o['in']] = f'{pre}.{comp}' if pre else comp
            elif 'thm' in o:
                t = o['thm']
                n = names[t['name']]
                if n in listed:
                    thms.append((i, n, t['type'], t['value']))
    if len(thms) < 2:
        print(f'only {len(thms)} library theorems in the export', file=sys.stderr)
        sys.exit(1)
    # the target, and the latest earlier library theorem with another statement
    k = next((j for j, t in enumerate(thms) if t[1] == target), None) if target else len(thms) - 1
    if k is None:
        print(f'{target} is not a library theorem of the export', file=sys.stderr)
        sys.exit(1)
    b = thms[k]
    a = next((t for t in reversed(thms[:k]) if t[2] != b[2]), None)
    if a is None:
        print('no two library theorems with different statements', file=sys.stderr)
        sys.exit(1)
    swap = {b[0]: a[3]}
    with open(src, 'rb') as f, open(out, 'wb') as g:
        for i, raw in enumerate(f):
            if i in swap:
                o = json.loads(raw)
                o['thm']['value'] = swap[i]
                raw = (json.dumps(o, separators=(',', ':')) + '\n').encode()
            g.write(raw)
    print(f'the proof of {b[1]} (line {b[0] + 1}) replaced by that of {a[1]} '
          f'(line {a[0] + 1})')
    print(f'first tampered: {b[1]}')


if __name__ == '__main__':
    main()
