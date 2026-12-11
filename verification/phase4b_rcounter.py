r"""Phase 4b, unit B11 (docs/design-phase4b.md): does the published IDC* (Shpitser and Pearl
2008, Fig. 12) say NO on the suspected counterexample to conjecture R?

    P(V3_{v1=0} = 1 | V1_{v0=0} = 0, V2_{v0=0} = 0, V2_{v0=1} = 1)

on the chain V0 -> V1 -> V2 -> V3, without latents and with V0 <-> V3
(PearlDoCalculus/Examples/RCounter.lean proves that it is identifiable, and that the amended
IDC* says NO).

Usage: python3 -I verification/phase4b_rcounter.py verification     (a few seconds)

Line 4 of Fig. 12 works on the merged counterfactual graph of make-cg (Fig. 10) and picks
"some" y_x in delta'. The printed text leaves open, or gets wrong (G4), three things, so
every combination is run, with every order of picking the events:
  cond   whether line 4 conditions on the other events of delta' (printed: no);
  subst  whether the events of delta' below y_x get the subscript y (printed: no);
  order  which event moves first.
A merged node whose copies have different parents keeps one, picked "arbitrarily" (SP08):
the random one (as phase4_checks.make_cg does, and Tikka's paper says), or the fixed one.
The value returned is compared with P(V3_{v2=0} = 1) in random exact binary models.
Line 5 is run twice: P'(delta) as the sum of P' over gamma's values (SP08, p. 1963;
phase4_checks.idcstar), and as the check on delta (as in Lean).
"""
import itertools
import os
import random
import sys
from collections import Counter

sys.path.insert(0, os.path.abspath(sys.argv[1]))
import phase4b_oracle as O  # noqa: E402

P, R = O.P, O.R
CHAIN = [[], [0], [1], [2]]
GAMMA = [(3, ((1, 0),), 1)]
DELTA = [(1, ((0, 0),), 0), (2, ((0, 0),), 0), (2, ((0, 1),), 1)]
REWRITTEN = [(3, ((2, 0),), 1)]


def name(e):
    v, s, x = e
    return f"V{v}" + ('_{' + ','.join(f'v{a}={b}' for a, b in s) + '}' if s else '') + f'={x}'


def merged(G, events, fixed):
    """make-cg; with `fixed`, a merged node keeps a fixed parent where it has the choice."""
    cg = P.make_cg(G, events)
    if cg is None or not fixed:
        return cg
    for r, ps in cg.parents.items():
        for p in ps:
            for (_, w) in cg.members[r]:
                if cg.fixed[cg.find((p, w))]:
                    ps[p] = cg.find((p, w))
    cg.an, stack = set(), list(cg.targets)
    while stack:
        w = stack.pop()
        if w not in cg.an:
            cg.an.add(w)
            stack.extend(cg.parents[w].values())
    cg.rand = sorted(r for r in cg.an if not cg.fixed[r])
    return cg


def line4(G, g, d, cond, subst, fixed):
    """The events of delta that line 4 may move on the merged graph, each with the next
    pair; None if make-cg says INCONSISTENT."""
    cg = merged(G, g + d, fixed)
    if cg is None:
        return None
    gcls = set(cg.find((v, s)) for (v, s, _) in g)
    nodes, edges = P.cg_dag(G, cg)
    out = []
    for (v, s, x) in d:
        c = cg.find((v, s))
        if c in gcls:
            continue
        e2 = [(a, b) for (a, b) in edges if a != c]
        Cs = (set(cg.find((u, t)) for (u, t, _) in d) - {c}) if cond else set()
        if P.dsep(nodes, e2, {c}, gcls, Cs):
            de = P.descendants(cg, c)

            def sub(e):
                u, t, y = e
                return (u, P.S({**dict(t), v: x}), y) if cg.find((u, t)) in de else e
            nd = [e for e in d if cg.find((e[0], e[1])) != c]
            out.append(((v, s, x), [sub(e) for e in g], [sub(e) if subst else e for e in nd]))
    return out


def runs(G, g, d, cond, subst, fixed, path=()):
    """Every run of lines 2 to 4: (events moved, the pair line 5 gets)."""
    mv = line4(G, g, d, cond, subst, fixed)
    if not mv:
        yield path, g, d
        return
    for e, ng, nd in mv:
        yield from runs(G, ng, nd, cond, subst, fixed, path + (name(e),))


def line5(G, g, d, M, kind):
    num = P.ctfid(G, g + d, M)
    if kind == 'lean':
        den = P.ctfid(G, d, M) if d else 1
    else:
        den = sum(P.ctfid(G, [(v, s, y) for (v, s, _), y in zip(g, ys)] + d, M)
                  for ys in itertools.product((0, 1), repeat=len(g)))
    return num / den


def main():
    for bi in ([], [(0, 3)]):
        G = P.ADMG(4, CHAIN, bi)
        print(f"\n== chain, latents {bi or 'none'} ==")
        cg = P.make_cg(G, GAMMA + DELTA)
        same = cg.find((2, ((1, 0),))) == cg.find((2, ((0, 0),)))
        print('  make-cg merges V2_{v1=0} with V2_{v0=0}:', same)
        D = O.Decider(G)
        for t in ('T0', 'T1', 'T2', "T2'"):
            print(f"  candidate test {t}:", D.decide(GAMMA, DELTA, t)[:2])
        rng = random.Random(11)
        Ms = []
        while len(Ms) < 20:
            M = P.SCM(G, rng)
            if M.prob(DELTA) != 0:
                Ms.append(M)
        for cond, subst, fixed in itertools.product((False, True), repeat=3):
            tag = ('printed' if not cond and not subst else
                   'G4 repaired' if cond and subst else 'half repaired')
            print(f"  line 4 with cond={cond} subst={subst} ({tag}), keeping the",
                  'fixed' if fixed else 'random', 'parent:')
            for path, g, d in runs(G, GAMMA, DELTA, cond, subst, fixed):
                res = Counter()
                for kind in ('sum', 'lean'):
                    for M in Ms:
                        v = R.run(line5, G, g, d, M, kind)
                        res[kind, 'FAIL' if v == 'FAIL' else
                            'right' if v == M.prob(GAMMA + DELTA) / M.prob(DELTA)
                            == M.prob(REWRITTEN) else 'WRONG'] += 1
                print('    moves', ', '.join(path) or 'none', '| line 5 gets P(',
                      ', '.join(map(name, g)), '|', ', '.join(map(name, d)), ') |',
                      {f'{k[0]}:{k[1]}': n for k, n in sorted(res.items())})


if __name__ == '__main__':
    main()
