r"""Phase 4b, unit C9 (docs/design-phase4b.md, section "C9"): on which queries of D12's corpus does
the step M of `idcStarM` change anything, and how many of those are among the queries that check
C5 (Lean's idcStarM against its port) has not settled?

Usage: python3 -I verification/phase4b_c9.py . [--left N] [--reports DIR] [--keys F]
  --left N       how many queries are left (default 13752, after run #14, 50422153529)
  --reports DIR  the unpacked artifact `lean-cross-m-report` of every run of the chain, or
                 `lean-cross-m-previous` and the last report: the left queries are then read from
                 the results, and the counts are exact. Without it they are reconstructed, see below
  --keys F       writes the keys of the left queries, one per line, with the port's class and what
                 M does on them (tab-separated)
  No Lean. The recorded output is phase4b_c9_output.txt. Exit 1 if an assertion below fails.

**What M does on a query** (both counted over every round in which M runs):
  not reached  lines 1 to 3 answer in the first round; idcStarM and idcStarA are the same lines;
  unchanged    M runs, and gives back its input, the same lists, in every round;
  changed      in some round M's output differs from its input: an event rewritten, or events of
               delta dropped. Compared as lists: phase4b_b14.M_CHANGED misses a rewrite of an
               event of delta into a copy of another one.

**Two forms.** The port keeps every subscript minimized (`norm`); Lean's lists are raw: subscripts
as given, or as step4 leaves them, and events that set their own vertex stay. M minimizes what it
rewrites, so Lean's M can change a list on which the port's does not. `run_raw` is the port
on the raw lists, as Lean's definitions read; "raw" counts are the ones that bear on Lean. It is
asserted that both forms, and the port of idcStarA, give one class on every query.

**The reconstruction.** A shard runs its queries by the number of Lean vertices, then in corpus
order, and the reruns cut that order into shards by the index modulo 20. So the queries left are,
up to shards that run ahead of others or were lost, and up to timeouts, the last N in that order.
Printed besides: bounds that use only that the sizes are taken in order (every query of a size
above the boundary size is left, every query below it is settled).
"""
import os
import sys
from collections import Counter

ROOT = os.path.abspath(sys.argv[1])
VER = os.path.join(ROOT, 'verification')
sys.path.insert(0, VER)
_argv = sys.argv
sys.argv = [_argv[0], ROOT]
import phase4b_cross as X  # noqa: E402
import phase4b_cross_full as F  # noqa: E402
sys.argv = [_argv[0], VER]
import phase4b_b14 as B  # noqa: E402
sys.argv = _argv
O, R, P, C = B.O, B.R, B.P, B.C

CLASSES = ('YES', 'L1', 'L2', 'residual')
KINDS = ('not reached', 'unchanged', 'changed')


def kind(steps):
    if not steps:
        return 'not reached'
    return 'changed' if any(a != b for a, b in steps) else 'unchanged'


def parts(steps):
    """Of a changed query: M rewrote an event, M dropped events of delta (some round)."""
    drop = any(len(b[1]) < len(a[1]) for a, b in steps)
    rw = any(a[0] != b[0] or any(e not in a[1] for e in b[1]) or
             (len(a[1]) == len(b[1]) and a[1] != b[1]) for a, b in steps)
    return rw, drop


STEPS = []
_merge_step = B.merge_step


def _recorded(CG, g, d):
    out = _merge_step(CG, g, d)
    STEPS.append(((list(g), list(d)), (list(out[0]), list(out[1]))))
    return out


B.merge_step = _recorded


def run_raw(D, gamma, delta):
    """`idcStarM` on the raw lists. Returns (class, the steps of M, the moves of line 4)."""
    G, CG = D.G, D.CG
    g, d = [tuple(e) for e in gamma], [tuple(e) for e in delta]
    steps, fuel, moves = [], len(delta), 0

    def check(q):
        n = R.norm(G, q)
        return 'zero' if n is None else D.check(n)

    def copy(e):
        return (e[0], tuple(sorted(P.minimize(G, e[0], e[1]))))

    def own(e):
        return e[0] in dict(e[1])

    while True:
        if check(d) == 'zero':
            return 'YES', steps, moves
        kept = []
        for i, e in enumerate(g):  # dropImplied, impliedB
            rest = kept + g[i + 1:] + d
            if not (dict(e[1])[e[0]] == e[2] if own(e) else D.implied(rest, e)):
                kept.append(e)
        g = kept
        if check(g + d) == 'zero' or not g:
            return 'YES', steps, moves
        a = (g, d)
        g, d = _merge_step(CG, g, d)
        steps.append(((list(a[0]), list(a[1])), (list(g), list(d))))
        mv = None
        if fuel:  # test4 and step4
            q = [(*copy(e), e[2]) for e in g + d if not own(e)]
            nodes, par, alln, edges = R.copy_graph(G, q)
            gc = {copy(e) for e in g if not own(e)}
            dc = {copy(e) for e in d if not own(e)}
            for e in d:
                if own(e) or copy(e) in gc:
                    continue
                c = copy(e)
                if P.dsep(alln, [x for x in edges if x[0] != c], {c}, gc, dc - {c}):
                    mv = (c, e[2], R.desc(nodes, par, c))
                    break
        if mv is None:
            break
        c, x, de = mv

        def move(e):
            if own(e) or copy(e) not in de:
                return e
            return (e[0], P.S({**dict(e[1]), c[0]: x}), e[2])
        g, d = [move(e) for e in g], [move(e) for e in d if own(e) or copy(e) != c]
        fuel -= 1
        moves += 1
    cd, cj = check(d) != 'fail', check(g + d) != 'fail'
    return ('YES' if cd and cj else 'L1' if cd else 'L2' if cj else 'residual'), steps, moves


def table(title, rows, col):
    print(f'\n{title} ({len(rows)} queries)')
    print('| class | queries | M not reached | M runs, unchanged | M changes something | '
          'of these: rewrites only | drops only | both |')
    print('|---|---|---|---|---|---|---|---|')
    for c in CLASSES + ('all',):
        rs = [r for r in rows if c in ('all', r['cls'])]
        k = Counter(r[col] for r in rs)
        p = Counter(r[col + ' parts'] for r in rs if r[col] == 'changed')
        print(f'| {c} | {len(rs)} | ' + ' | '.join(str(k[x]) for x in KINDS) +
              f' | {p[(True, False)]} | {p[(False, True)]} | {p[(True, True)]} |')


def main():
    args = sys.argv[2:]
    opt = {a: args[i + 1] for i, a in enumerate(args) if a.startswith('--')}
    nleft = int(opt.get('--left', 13752))
    rows, deciders = [], {}
    for i, (key, G, g, d) in enumerate(X.corpus()):
        D = deciders.setdefault((tuple(G.pa), tuple(G.bi)), O.Decider(G))
        STEPS.clear()
        rm = B.run(D, g, d, True)
        steps = list(STEPS)
        ra = B.run(D, g, d, False)
        m, a = B.cls(rm), B.cls(ra)
        raw, rsteps, moves = run_raw(D, g, d)
        assert a == m == raw, f'{key}: idcStarA {a}, idcStarM {m}, raw {raw}'
        assert rm[3] == moves, f'{key}: the port moves {rm[3]} times, on raw lists {moves}'
        # the hypotheses of idcStarA_exact and idcStarM_sound on the query that Lean gets: no edge
        # into a latent (lean_line's latents are roots), and no event on or under a latent
        es = [tuple(map(int, e.split('-'))) for e in X.lean_line(key, G, g, d).split('|')[2].split(',')
              if e]
        assert all(v < G.n for _, v in es), f'{key}: an edge into a latent'
        assert all(v < G.n and all(u < G.n for u, _ in s) for v, s, _ in list(g) + list(d)), key
        rows.append({'key': key, 'i': i, 'size': G.n + len(G.bi), 'cls': m,
                     'port': kind(steps), 'port parts': parts(steps), 'raw': kind(rsteps),
                     'raw parts': parts(rsteps), 'rounds': len(rsteps), 'moves': moves, 'a moves': ra[3]})
    print(f'corpus: {len(rows)} queries; the ports of idcStarA and idcStarM, and idcStarM on the '
          'raw lists, give one class on every query')
    print('the latents are roots and every event is observed, on every query')
    print('normalised against raw: ' + ', '.join(
        f'{a} / {b}: {n}' for (a, b), n in sorted(Counter(
            (r['port'], r['raw']) for r in rows).items())))
    table('Whole corpus, port', rows, 'port')
    table('Whole corpus, raw lists', rows, 'raw')

    order = sorted(rows, key=lambda r: (r['size'], r['i']))
    if '--reports' in opt:
        und = {r['key'] for r in F.combine(F.load(opt['--reports'])) if F.undecided(r)}
        left = [r for r in order if r['key'] in und]
        assert len(left) == len(und)
        how = 'read from the runs\' reports'
    else:
        left = order[-nleft:]
        how = 'RECONSTRUCTED: the last in the order of the shards'
    print(f'\nleft: {len(left)} queries, {how}')
    sizes = Counter(r['size'] for r in left)
    print('by Lean vertices: ' + ', '.join(f'{s}: {sizes[s]} of '
                                          f'{sum(r["size"] == s for r in rows)}' for s in sorted(sizes)))
    table('Left, port', left, 'port')
    table('Left, raw lists', left, 'raw')
    if '--reports' not in opt:
        b = left[0]['size']
        above = [r for r in rows if r['size'] > b]
        at = [r for r in rows if r['size'] == b]
        take = nleft - len(above)
        print(f'\nbounds from the sizes alone: {len(above)} left queries have over {b} Lean '
              f'vertices, and {take} of the {len(at)} with {b} are left')
        print('| class | M does (raw) | at least | reconstructed | at most |')
        print('|---|---|---|---|---|')
        for c in CLASSES + ('all',):
            for k in KINDS + ('any',):
                def hit(r):
                    return c in ('all', r['cls']) and k in ('any', r['raw'])
                hi, ha = sum(map(hit, above)), sum(map(hit, at))
                print(f'| {c} | {k} | {hi + max(0, take - (len(at) - ha))} | '
                      f'{sum(map(hit, left))} | {hi + min(take, ha)} |')
    print()
    for what, rs in (('corpus', rows), ('left', left)):
        for col, name in (('rounds', 'rounds in which M runs'), ('moves', 'moves of line 4'),
                          ('a moves', 'moves of line 4 in idcStarA')):
            print(f'{what}, {name}: ' + ', '.join(
                f'{k}: {n}' for k, n in sorted(Counter(r[col] for r in rs).items())))
    print('left, by Lean vertices, class and what M does (raw):')
    for k, n in sorted(Counter((r['size'], r['cls'], r['raw']) for r in left).items()):
        print('  ', *k, n)
    if '--keys' in opt:
        with open(opt['--keys'], 'w', encoding='utf-8') as fh:
            fh.write(''.join(f'{r["key"]}\t{r["size"]}\t{r["cls"]}\t{r["raw"]}\n' for r in left))
    print('C9 OK')
    return 0


if __name__ == '__main__':
    sys.exit(main())
