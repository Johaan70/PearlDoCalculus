r"""Phase 4, D10: the numbers of docs/review-phase4.md that no earlier check prints.

Usage: python3 -I verification/phase4_review_checks.py verification
  Runs in about 15 seconds. Output: verification/phase4_review_checks_output.txt.

It uses the code of D6 (phase4_checks.py) and D9 (phase4_idc_reference.py) unchanged, on
D9's 1 209 queries (seed 20261204), and exact rational arithmetic throughout. Parts:

  (a) G7, E1 with a ternary X (review, G7): two explicit models on X -> Y, X <-> Y that
      agree on P* and on P(X=0 | Y_{x=0}=0), but differ on the factor P(X=1, Y_{x=0}=0).
  (b) G7, E3 on two vertices (review, G7): X -> Y, X <-> Y, all binary, two explicit
      models that agree on P* and differ on P(X=0 | Y=1, Y_{x=0}=1).
  (c) G7, E3 on four vertices (D9's instance): the three couplings of one random positive
      model, their conditionals, and the factor at V1 = 0 and V1 = 1.
  (d) G6, E2: the readings t, a and m, and the check on gamma+delta and on delta.
  (e) G6, reading m's certain failures:
      * m with line 5 replaced by Lean's (ID*(gamma'+delta') / ID*(delta'));
      * the reading closest to the printed text: m's line 4 on the merged graph, subscripts
        minimized at every step, line 3 (INCONSISTENT gives 0), and Lean's line 5.
  (f) G6, query (198, 2): reading m with and without G4's conditioning set and
      substitution, and P(gamma | delta) against P(V0 = 0) in three positive random models.
"""
import sys
import random
import itertools
from fractions import Fraction as F

sys.path.insert(0, sys.argv[1])
import phase4_checks as P            # noqa: E402  (D6)
import phase4_idc_reference as R     # noqa: E402  (D9; its main() is not run on import)

SEED = R.SEED


def couplings(M, g, d):
    """The conditional P(g | d) under the three couplings of M's response functions."""
    out = {}
    for c in ('orig', 'indep', 'como'):
        pd = P.prob_coupling(M, d, c)
        out[c] = None if pd == 0 else P.prob_coupling(M, g + d, c) / pd
    return out


def show(d):
    return '{' + ', '.join(f'{k}: {v}' for k, v in d.items()) + '}'


# ------------------------------------------------------------------- (a) E1, ternary X

def part_a():
    """U uniform on {0,1,2}, X = U, N ~ Bernoulli(1/5) independent, Y_x = f(x, U) xor N.
    Model A: f(0,u) = [u == 2]; model B: f(0,u) = [u == 1]; f(1,u) = [u == 0] and
    f(2,u) = 0 in both."""
    print('(a) G7, E1 with ternary X: X -> Y, X <-> Y, query P(X=0 | Y_{x=0}=0)')
    eps = F(1, 5)
    common = {1: lambda u: int(u == 0), 2: lambda u: 0}
    models = {'A': {0: lambda u: int(u == 2), **common},
              'B': {0: lambda u: int(u == 1), **common}}

    def units():
        for u, n in itertools.product(range(3), (0, 1)):
            yield u, n, F(1, 3) * (eps if n else 1 - eps)

    def pr(f, ev):
        return sum((p for u, n, p in units() if ev(u, n, f)), F(0))
    laws = {}
    for name, f in models.items():
        obs = {(x, y): pr(f, lambda u, n, f, x=x, y=y: u == x and (f[u](u) ^ n) == y)
               for x in range(3) for y in (0, 1)}
        do = {(x, y): pr(f, lambda u, n, f, x=x, y=y: (f[x](u) ^ n) == y)
              for x in range(3) for y in (0, 1)}
        laws[name] = (obs, do)
        q = (pr(f, lambda u, n, f: u == 0 and (f[0](u) ^ n) == 0)
             / pr(f, lambda u, n, f: (f[0](u) ^ n) == 0))
        fac = pr(f, lambda u, n, f: u == 1 and (f[0](u) ^ n) == 0)
        print(f'  model {name}: P(X,Y) = {show(obs)}')
        print(f'  model {name}: P_x(Y) = {show(do)}')
        print(f'  model {name}: observed law positive: {min(obs.values()) > 0}; '
              f'P(X=0 | Y_{{x=0}}=0) = {q}; factor P(X=1, Y_{{x=0}}=0) = {fac}')
    print(f'  A and B agree on P*: {laws["A"] == laws["B"]}')


# ------------------------------------------------------------- (b) E3, two vertices

def part_b():
    """X a fair coin, no confounding. Model A: Y_0 = Y_1 = e, one fair coin.
    Model B: Y_0, Y_1 independent fair coins."""
    print('(b) G7, E3 on two vertices: X -> Y, X <-> Y, query P(X=0 | Y=1, Y_{x=0}=1)')
    half = F(1, 2)
    # a unit: (x, y0, y1) with its weight
    models = {
        'A': [((x, e, e), half * half) for x in (0, 1) for e in (0, 1)],
        'B': [((x, a, b), half * half * half) for x in (0, 1) for a in (0, 1) for b in (0, 1)],
    }
    laws = {}
    for name, units in models.items():
        def pr(ev):
            return sum((p for u, p in units if ev(*u)), F(0))
        obs = {(x, y): pr(lambda X, y0, y1, x=x, y=y: X == x and (y0, y1)[X] == y)
               for x in (0, 1) for y in (0, 1)}
        do = {(x, y): pr(lambda X, y0, y1, x=x, y=y: (y0, y1)[x] == y)
              for x in (0, 1) for y in (0, 1)}
        laws[name] = (obs, do)
        num = pr(lambda X, y0, y1: X == 0 and (y0, y1)[X] == 1 and y0 == 1)
        den = pr(lambda X, y0, y1: (y0, y1)[X] == 1 and y0 == 1)
        fac0 = num
        fac1 = pr(lambda X, y0, y1: X == 1 and y1 == 1 and y0 == 1)
        print(f'  model {name}: observed law positive: {min(obs.values()) > 0}; '
              f'query = {num / den}; factor at x\'=0: {fac0}, at x\'=1: {fac1}')
    print(f'  A and B agree on P*: {laws["A"] == laws["B"]}')


# ---------------------------------------------------------- (c) E3, D9's four vertices

def part_c():
    print('(c) G7, E3 on four vertices (D9): 1->2, 1->3, 2->3, 0<->1, 1<->3; '
          'P(V1=0 | V2=0, V3=1, V3_{v1=0,v2=0}=1)')
    G = P.ADMG(4, [[], [], [1], [1, 2]], [(0, 1), (1, 3)])
    g = [(1, (), 0)]
    d = [(2, (), 0), (3, (), 1), (3, P.S({1: 0, 2: 0}), 1)]
    wr = random.Random(SEED + 3)
    for k in range(12):
        M = P.SCM(G, wr)
        if not R.positive(M):
            continue
        c = couplings(M, g, d)
        if None not in c.values() and len(set(c.values())) > 1:
            print(f'  model {k} (positive): conditionals under the couplings {show(c)}')
            for y in (0, 1):
                fac = {cc: P.prob_coupling(M, [(1, (), y)] + d, cc)
                       for cc in ('orig', 'indep', 'como')}
                print(f'  factor at V1={y}: {show(fac)}')
            return
    print('  no witness found in 12 models')


# ------------------------------------------------------------------------ (d) E2

def part_d():
    print('(d) G6, E2: 0->1->2, 0<->1, 1<->2; gamma = (V1_{v2=1}=1, V2=0), '
          'delta = (V1=1, V2_{v0=1}=1, V2_{v1=1}=0)')
    G = P.ADMG(3, [[], [0], [1]], [(0, 1), (1, 2)])
    g = [(1, P.S({2: 1}), 1), (2, (), 0)]
    d = [(1, (), 1), (2, P.S({0: 1}), 1), (2, P.S({1: 1}), 0)]
    rng = random.Random(SEED + 2)
    M = P.SCM(G, rng)
    while M.prob(d) == 0 or not R.positive(M):
        M = P.SCM(G, rng)
    print(f'  truth {M.prob(g + d) / M.prob(d)}; couplings {show(couplings(M, g, d))}')
    print(f'  t = {R.run(R.idc_twin, G, g, d, M, "lean")}, '
          f'a = {R.run(R.idc_twin, G, g, d, M, "lean", True)}, '
          f'm = {R.run(P.idcstar, G, g, d, M, True, True)}')
    print(f'  check(gamma+delta) = {R.run(P.ctfid, G, g + d, M)}, '
          f'check(delta) = {R.run(P.ctfid, G, d, M)}')


# ------------------------------------------------------- (e) reading m's failures

def final_pair(G, gamma, delta, M, normalize):
    """Run reading m (D6's idcstar, G4 repaired) and return the pair that reaches line 5
    (or line 3), by intercepting its recursion. With normalize, subscripts are minimized
    at every step (D9's norm)."""
    state = {'g': gamma, 'd': delta}
    orig = P.idcstar

    def rec(G_, g_, d_, M_, cond=True, subst=True, rng=None, trace=None):
        if normalize:
            g_, d_ = R.norm(G_, g_), R.norm(G_, d_)
        state['g'], state['d'] = g_, d_
        if g_ is None or d_ is None:
            return 'STOP'
        return orig(G_, g_, d_, M_, cond, subst, rng, trace)
    P.idcstar = rec
    try:
        rec(G, gamma, delta, M)
    except P.Fail:
        pass
    finally:
        P.idcstar = orig
    return state['g'], state['d']


def lean_line5(G, g, d, M):
    if g is None:
        return F(0)
    if d is None:
        return 'UNDEFINED'
    if P.make_cg(G, g + d) is None:  # line 3: INCONSISTENT
        return F(0)
    num = R.run(P.ctfid, G, g + d, M)
    den = R.run(P.ctfid, G, d, M)
    if 'FAIL' in (num, den):
        return 'FAIL'
    return num / den


def part_e(rows):
    print('(e) G6, reading m: its failures on certainly identifiable queries')
    print('    (certainly identifiable: t succeeds, or Lemma 3 under reading (A) does not '
          'say NONID, as in D9)')
    cert = {}
    for r in rows:
        G, M, g, d = r['G'], r['M'], r['g'], r['d']
        tl = R.run(R.idc_twin, G, g, d, M, 'lean')
        ref = R.lemma3(G, g, d, M, 'mrg')[0]
        cert[(r['i'], r['j'])] = tl != 'FAIL' or ref != 'NONID'
    # m as in D9 (line 5: P' summed over gamma's values)
    fails = [r for r in rows if R.run(P.idcstar, r['G'], r['g'], r['d'], r['M'], True, True)
             == 'FAIL' and cert[(r['i'], r['j'])]]
    print(f'  m as in D9 (line 5 summed over gamma): {len(fails)} certain failures')
    ok = 0
    rest = []
    for r in fails:
        g, d = final_pair(r['G'], r['g'], r['d'], r['M'], False)
        v = lean_line5(r['G'], g, d, r['M'])
        if v != 'FAIL' and v == r['truth']:
            ok += 1
        else:
            rest.append((r['i'], r['j']))
    print(f'  of these, with Lean\'s line 5: {ok} succeed with the right value; '
          f'still failing: {rest}')
    # the reading closest to the printed text
    st = {}
    left = []
    wrong = []
    for r in rows:
        g, d = final_pair(r['G'], r['g'], r['d'], r['M'], True)
        v = lean_line5(r['G'], g, d, r['M'])
        if v == 'FAIL':
            k = 'fail, certainly identifiable' if cert[(r['i'], r['j'])] else 'fail, other'
            if cert[(r['i'], r['j'])]:
                left.append((r['i'], r['j']))
        else:
            k = 'succeeds'
            if v != r['truth'] and v != 'UNDEFINED':
                wrong.append((r['i'], r['j']))
        st[k] = st.get(k, 0) + 1
    print('  closest printed reading (merged line 4, minimized subscripts, Lean\'s line 5): '
          + ', '.join(f'{k} {v}' for k, v in sorted(st.items())))
    print(f'    certain failures: {left}; wrong values: {wrong}')


# --------------------------------------------------------------- (f) query (198, 2)

def part_f(rows):
    print('(f) G6, query (198, 2): chain 0->1->2, no latents; gamma = (V0_{v2=0}=0), '
          'delta = (V2_{v0=0}=1, V2_{v1=0}=1)')
    r = next(r for r in rows if (r['i'], r['j']) == (198, 2))
    G, M, g, d = r['G'], r['M'], r['g'], r['d']
    print(f'  graph: parents {G.pa}, bidirected {G.bi}; gamma {g}; delta {d}')
    for cond in (True, False):
        for subst in (True, False):
            tr = []
            v = R.run(P.idcstar, G, g, d, M, cond, subst, None, tr)
            print(f'  reading m, conditioning set {cond}, substitution in delta {subst}: '
                  f'{v}, moves {tr}')
    print(f'  t = {R.run(R.idc_twin, G, g, d, M, "lean")}; D9\'s model: truth {r["truth"]}, '
          f'P(V0=0) = {M.prob([(0, (), 0)])} (not positive)')
    rng = random.Random(7)
    k = 0
    while k < 3:
        M2 = P.SCM(G, rng)
        if not R.positive(M2) or M2.prob(d) == 0:
            continue
        k += 1
        print(f'  positive model {k}: P(gamma | delta) = {M2.prob(g + d) / M2.prob(d)}, '
              f'P(V0=0) = {M2.prob([(0, (), 0)])}')


def main():
    part_a()
    part_b()
    part_c()
    part_d()
    rows = R.queries()
    part_e(rows)
    part_f(rows)


if __name__ == '__main__':
    main()
