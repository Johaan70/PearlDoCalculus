r"""Phase 4b, unit B15 (docs/design-phase4b.md, section "B15"): the query of B10's second run that
neither of B11's tests explains, decided exactly.

On V0 -> V1 -> V2, V0, V1, V2 -> V3, V0 <-> V2, V1 <-> V3, for (a, b) = (0, 1) and (1, 0):

    P(V0 = a | V1_{v0=a} = 0, V2_{v0=a} = 0, V3_{v0=b,v1=0} = 0)

It is identifiable (PearlDoCalculus/Examples/DeltaSplit.lean): the merges given delta rewrite
delta (not gamma), and delta then splits into V2_{v1=0} = 0, which stays, and a part that reads
no response function gamma reads, which drops out:

    P(gamma | delta) = P(V0 = a | V2_{v1=0} = 0)
                     = P(V0 = a) P(V2 = 0 | V0 = a, V1 = 0) / sum_v P(V0 = v) P(V2 = 0 | V0 = v, V1 = 0).

Usage: python3 -I verification/phase4b_b15.py verification     (about half a minute)

1. What B10 sees: `decide` says NO (residual, case D), nothing separates, and both B11 tests
   say no (as phase4b_four.py's `query`).
2. `decide` on delta rewritten by the merges (delta1: V3's event; delta2: V2's event too) and
   on the part that stays (delta_a): YES.
3. make-cg merges V2_{v0=b,v1=0} (V3's parent in V3_{v0=b,v1=0}) with V2_{v0=a}; the published line
   4 (SP08 Fig. 12) on the merged graph, under the eight readings of phase4b_rcounter.py and
   under the same with fixed nodes as constants (`const`: no edge out of a fixed node), with
   every order: the value line 5 returns is compared with P(gamma | delta) in random exact
   models.
4. The formula above, exactly (fractions), in random models with a positive observed law and
   P(delta) > 0: value sets of 2 or 3, noise of 2 or 3 values, latents of 3 values.
"""
import itertools
import os
import random
import sys
from collections import Counter
from fractions import Fraction as F

sys.argv = sys.argv[:2] + ['query']  # phase4b_four reads the path from argv[1]
sys.path.insert(0, os.path.abspath(sys.argv[1]))
import phase4b_four as B10  # noqa: E402
import phase4b_rcounter as RC11  # noqa: E402

O, P, R = B10.O, B10.P, RC11.R
PA, BI = [[], [0], [1], [0, 1, 2]], [[0, 2], [1, 3]]


def queries(a, b):
    g = [(0, (), a)]
    d = [(1, ((0, a),), 0), (2, ((0, a),), 0), (3, ((0, b), (1, 0)), 0)]
    d1 = [(1, ((0, a),), 0), (2, ((0, a),), 0), (3, ((0, b), (1, 0), (2, 0)), 0)]
    d2 = [(1, ((0, a),), 0), (2, ((1, 0),), 0), (3, ((0, b), (1, 0), (2, 0)), 0)]
    return g, d, d1, d2, [(2, ((1, 0),), 0)]


def part1_2(G, a, b):
    D, st = O.Decider(G), Counter()
    g, d, d1, d2, da = queries(a, b)
    v, how, pair, _ = D.decide(g, d)
    print(f'  decide on the query: {v} {how}, case {B10.RC.case_of(D, *pair) if how == "residual" else "-"}')
    print('  separated by:', B10.classify(D, *pair, st, []), '| B11:', B10.b11(D, g, d),
          '| B11 with gamma:', B10.b11_gamma(D, g, d))
    ok = v == 'NO' and how == 'residual' and B10.b11(D, g, d) is None and B10.b11_gamma(D, g, d) is None
    for nm, dd in (('delta1 (V3 rewritten)', d1), ('delta2 (V2 too)', d2), ('delta_a', da)):
        r = D.decide(g, dd)
        print(f'  decide on (gamma, {nm}): {r[0]} {r[1]}')
        ok = ok and r[0] == 'YES'
    return ok


CG_DAG = P.cg_dag


def const_dag(G, cg):
    """The reading `const`: a fixed node is a constant, so no edge out of it carries dependence."""
    nodes, edges = CG_DAG(G, cg)
    return nodes, [(c, r) for (c, r) in edges if not cg.fixed.get(c, False)]


def part3(G, a, b):
    """Every run of the published line 4, under B11's eight readings (const = 0) and under the
    same with fixed nodes as constants (const = 1). Returns the runs that say YES, those that
    return a WRONG value, and whether make-cg merges V3's parent with V2_{v0=a}."""
    g, d, _, _, _ = queries(a, b)
    cg = P.make_cg(G, g + d)
    same = cg.find((2, ((0, b), (1, 0)))) == cg.find((2, ((0, a),)))
    print('  make-cg merges V2_{v0=b,v1=0} (V3\'s parent in V3_{v0=b,v1=0}) with V2_{v0=a}:', same)
    rng, Ms = random.Random(15), []
    while len(Ms) < 20:
        M = P.SCM(G, rng)
        if M.prob(d) != 0:
            Ms.append(M)
    yes, wrong = [], []
    for const, cond, subst, fixed in itertools.product((False, True), repeat=4):
        P.cg_dag = const_dag if const else CG_DAG
        try:
            for path, g2, d2 in RC11.runs(G, g, d, cond, subst, fixed):
                res = Counter()
                for kind in ('sum', 'lean'):
                    for M in Ms:
                        v = R.run(RC11.line5, G, g2, d2, M, kind)
                        res['FAIL' if v == 'FAIL' else
                            'right' if v == M.prob(g + d) / M.prob(d) else 'WRONG'] += 1
                tag = (const, cond, subst, fixed, path)
                if res['WRONG']:
                    wrong.append(tag)
                elif res['right']:
                    yes.append(tag)
                print(f'    const={const:d} cond={cond:d} subst={subst:d} '
                      f'keep={"fixed" if fixed else "random"}: moves', ', '.join(path) or 'none',
                      '| line 5 gets P(', ', '.join(map(RC11.name, g2)), '|',
                      ', '.join(map(RC11.name, d2)), ') |', dict(sorted(res.items())))
        finally:
            P.cg_dag = CG_DAG
    print(f'  runs that say YES: {len(yes)}; runs with a WRONG value: {len(wrong)}')
    return yes, wrong, same


def law(rng, k):
    w = [rng.randint(1, 9) for _ in range(k)]
    return [F(x, sum(w)) for x in w]


def part4(rng, trials=300):
    n = ok = 0
    for _ in range(trials):
        kv, ku = rng.choice([(2, 2), (2, 3), (3, 2)])
        lL, lM, lU = law(rng, 3), law(rng, 3), [law(rng, ku) for _ in range(4)]
        f0 = {k: rng.randrange(kv) for k in itertools.product(range(ku), range(3))}
        f1 = {k: rng.randrange(kv) for k in itertools.product(range(kv), range(ku), range(3))}
        f2 = {k: rng.randrange(kv) for k in itertools.product(range(kv), range(ku), range(3))}
        f3 = {k: rng.randrange(kv) for k in
              itertools.product(range(kv), range(kv), range(kv), range(ku), range(3))}

        def V(u, do):  # u = (L, M, U0, U1, U2, U3); L is V0 <-> V2, M is V1 <-> V3
            v0 = do.get(0, f0[u[2], u[0]])
            v1 = do.get(1, f1[v0, u[3], u[1]])
            v2 = do.get(2, f2[v1, u[4], u[0]])
            return v0, v1, v2, do.get(3, f3[v0, v1, v2, u[5], u[1]])
        us = [(u, lL[u[0]] * lM[u[1]] * lU[0][u[2]] * lU[1][u[3]] * lU[2][u[4]] * lU[3][u[5]])
              for u in itertools.product(range(3), range(3), *[range(ku)] * 4)]
        obs = Counter()
        for u, p in us:
            obs[V(u, {})] += p
        if len(obs) < kv ** 4:
            continue
        Pr = lambda pred: sum(q for o, q in obs.items() if pred(o))  # noqa: E731
        c = lambda v: (Pr(lambda o: o[:3] == (v, 0, 0)) /  # noqa: E731
                       Pr(lambda o: o[:2] == (v, 0)))
        for a, b in ((0, 1), (1, 0)):
            num = den = F(0)
            for u, p in us:
                if V(u, {0: a})[1:3] == (0, 0) and V(u, {0: b, 1: 0})[3] == 0:
                    den += p
                    num += p if V(u, {})[0] == a else 0
            if den == 0:
                continue
            n += 1
            ok += num / den == Pr(lambda o: o[0] == a) * c(a) / sum(
                Pr(lambda o, v=v: o[0] == v) * c(v) for v in range(kv))
    print(f'  {ok} of {n} (model, query) pairs with a positive observed law and P(delta) > 0:'
          ' P(gamma | delta) equals the formula exactly')
    return n > 0 and ok == n


def main():
    G, good = P.ADMG(4, PA, BI), True
    for a, b in ((0, 1), (1, 0)):
        print(f'== (a, b) = ({a}, {b}) ==')
        good = part1_2(G, a, b) and good
        yes, wrong, same = part3(G, a, b)
        # as stated in docs/design-phase4b.md, B15.3: none of B11's readings says YES; with
        # fixed nodes as constants, only G4's repair keeping the fixed parent, moving V3's
        # event first, says YES, and the half-repaired reading returns wrong values
        good = good and same and all(t[0] for t in yes + wrong) and \
            [t[1:4] for t in yes] == [(True, True, True)] and \
            all(t[1:3] == (True, False) for t in wrong) and len(wrong) > 0
    print('== the formula, exactly ==')
    good = part4(random.Random(15)) and good
    print('B15:', 'as stated' if good else 'NOT AS STATED')
    return 0 if good else 1


if __name__ == '__main__':
    sys.exit(main())
