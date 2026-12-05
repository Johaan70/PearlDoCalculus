r"""Phase 4b, check D11 (docs/design-phase4b.md, section 0): what is identifiable at the end of
the amended IDC*, on the queries where it fails.

Usage: python3 -I verification/phase4b_open_split.py verification      (about 30 seconds)

The queries are D9's (verification/phase4_idc_reference.py: D8's 1 209 conditional queries on
300 random graphs, seed 20261204), and D9's code is used unchanged: its amended IDC* ('a':
IDC* as in Lean, on the twin graph, with the events of gamma that make-cg merges with an event
of delta dropped at every step), its witness search (three couplings of one model) and its
certainty classes. A failure of 'a' is 'witnessed' when D9's search found two models that
agree on P* and give different conditionals, and 'open' when it found none and no sound
algorithm succeeds.

(a) For every failure of 'a', the pair (gamma', delta') that line 5 receives (after every move
    of line 4 and every drop of the amendment), and the symbolic check on delta' and on gamma'
    and delta' together. The check is the port of Ctf/Check.lean in verification/
    phase4_complete.py (class Check, definition by definition); like Ctf.ctfCheck it decides
    identifiability for every set of values (Ctf.ctfCheck_iff). The prototype of
    verification/phase4_symbolic.py is run beside it, and the two must agree on every pair.
    The classes:
      delta_ok/joint_fail    P(delta') is identifiable and P(gamma', delta') is not. Then
                             P(gamma | delta) is not identifiable, for some value sets
                             (lemma L1 of the note, from ctfCheck_iff).
      delta_fail/joint_ok    the converse case (lemma L2 of the note, not yet proved).
      delta_fail/joint_fail  the residual: neither is identifiable.
    The classes are crossed with D9's certainty ('witnessed' or 'open'). A witnessed query in
    a class that the note calls identifiable would be a contradiction; there is no such
    class here, since every query below is a failure of 'a'.

(b) Query (15, 3) of the residual, by hand and in exact arithmetic. The graph is V1 -> V2 and
    an isolated V0; the query is P(V2 = 0 | V2_{v1=0} = 0, V2_{v1=1} = 0) after minimization.
    With binary V1 it is 1 in every model (V2 is V2_{v1=0} or V2_{v1=1}). With V1 ternary it
    is not identifiable: two models with the same kernels (so the same P*, there being no
    latents) and a positive observed law give 1 and 5/6. D9's search uses binary values, so
    it cannot find this witness.
"""
import itertools
import os
import random
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.abspath(sys.argv[1]))
import phase4_checks as P  # noqa: E402
import phase4_idc_reference as R  # noqa: E402
import phase4_complete as C  # noqa: E402
from phase4_symbolic import sym_check  # noqa: E402

# ---------------------------------------------------------------- (a)


def final_pair(G, gamma, delta):
    """The pair that line 5 of 'a' receives; this is R.idc_twin(..., amend=True) without
    line 5. Returns 'ZERO', 'ONE' or (gamma', delta')."""
    g = R.norm(G, gamma)
    if g is None:
        return 'ZERO'
    d = R.norm(G, delta)
    cg = P.make_cg(G, g + d)
    if cg is None:
        return 'ZERO'
    dcls = set(cg.find((v, s)) for (v, s, _) in d)
    g = [e for e in g if cg.find((e[0], e[1])) not in dcls]
    if not g:
        return 'ONE'
    nodes, par, alln, edges = R.copy_graph(G, g + d)
    gcls = set((v, s) for (v, s, _) in g)
    for (v, s, x) in d:
        c = (v, s)
        if c in gcls:
            continue
        e2 = [(a, b) for (a, b) in edges if a != c]
        C = set((u, t) for (u, t, _) in d) - {c}
        if P.dsep(alln, e2, {c}, gcls, C):
            de = R.desc(nodes, par, c)
            ng = [(u, P.S({**dict(t), v: x}) if (u, t) in de else t, y) for (u, t, y) in g]
            nd = [(u, P.S({**dict(t), v: x}) if (u, t) in de else t, y)
                  for (u, t, y) in d if (u, t) != c]
            return final_pair(G, ng, nd)
    return (g, d)


def sym(q):
    """A concrete query as a symbolic one: value x of vertex v is the constant ('c', v, x)."""
    return [(v, {u: ('c', u, x) for u, x in s}, ('c', v, x)) for (v, s, x) in q]


def lean_check(G, q):
    """The port of Ctf.ctfCheck: 'zero', 'ok' or 'fail'. Labels are the concrete values."""
    ch = C.Check(C.Graph(G.n, [list(p) for p in G.pa], list(G.bi)),
                 [(v, dict(s), x) for (v, s, x) in q])
    ok = ch.run()
    return 'zero' if ch.zero else 'ok' if ok else 'fail'


def check(G, q, agree):
    a, b = lean_check(G, q), sym_check(G, sym(q))
    agree[a == b] = agree.get(a == b, 0) + 1
    return a


def part_a():
    rows = R.queries()
    wrng = random.Random(R.SEED + 1)
    count, ex, agree = {}, {}, {}
    for r in rows:
        G, M, g, d = r['G'], r['M'], r['g'], r['d']
        # exactly D9's main loop, so that its witness search sees the same random numbers
        tl = R.run(R.idc_twin, G, g, d, M, 'lean')
        am = R.run(R.idc_twin, G, g, d, M, 'lean', True)
        mm = R.run(P.idcstar, G, g, d, M, True, True)
        refs = {k: R.lemma3(G, g, d, M, k) for k in ('lit', 'litv', 'mrg', 'mrgg')}
        algs = dict(m=mm, t=tl, a=am)
        need = any(s == 'NONID' for s, _ in refs.values()) or 'FAIL' in algs.values()
        wit = R.witness(G, g, d, wrng) if need else False
        if am != 'FAIL':
            continue
        s = refs['mrg'][0]
        cert = 'witnessed' if wit else 'identifiable' if s != 'NONID' or tl != 'FAIL' \
            else 'open'
        fin = final_pair(G, g, d)
        assert fin not in ('ZERO', 'ONE'), 'a fails, so line 5 is reached'
        g2, d2 = fin
        sd, sj = check(G, d2, agree), check(G, g2 + d2, agree)
        assert sd != 'zero' and sj != 'zero', 'line 3 would have answered'
        cls = f'delta_{sd}/joint_{sj}'
        count[(cert, cls)] = count.get((cert, cls), 0) + 1
        ex.setdefault((cert, cls), []).append(((r['i'], r['j']), G.pa, G.bi, g, d, g2, d2))
    print('(a) failures of the amended IDC* (a), by D9 certainty and by the check at line 5')
    for k in sorted(count):
        print(f'    {k[0]:10s} {k[1]:22s} {count[k]}')
    for c in ('open', 'witnessed'):
        tot = sum(v for k, v in count.items() if k[0] == c)
        print(f'    {c}: {tot}')
    print(f'    the port of Ctf.ctfCheck and the prototype agree on {agree.get(True, 0)} checks, '
          f'disagree on {agree.get(False, 0)}')
    assert not agree.get(False), 'the two checks disagree'
    for k in sorted(ex):
        for e in ex[k][:2]:
            print('    example', k, 'query', e[0], 'parents', e[1], 'bidirected', e[2])
            print('        gamma', e[3], 'delta', e[4])
            print('        line 5 gets gamma\'', e[5], 'delta\'', e[6])
    return ex

# ---------------------------------------------------------------- (b)


def part_b(ex):
    # locate the query among the residual open failures
    hits = [e for e in ex.get(('open', 'delta_fail/joint_fail'), []) if e[0] == (15, 3)]
    assert hits, 'query (15, 3) is an open residual failure'
    _, pa, bi, g, d, g2, d2 = hits[0]
    print('(b) query (15, 3): parents', pa, 'bidirected', bi)
    print('    gamma', g, 'delta', d)
    print('    line 5 gets gamma\'', g2, 'delta\'', d2)
    assert pa == [(), (), (1,)] and bi == []
    assert g2 == [(2, (), 0)] and sorted(d2) == [(2, ((1, 0),), 0), (2, ((1, 1),), 0)]

    def models(k):
        """V0 uniform on {0,1}; V1 uniform on {0..k-1}; V2's response function r on V1's
        values, with r(0), r(1) independent fair bits, and for k = 3 the response r(2) equal
        to r(0) (model A) or an independent fair bit (model B)."""
        out = {}
        for name in ('A', 'B'):
            law = {}
            for bits in itertools.product((0, 1), repeat=k):
                if k == 3 and name == 'A':
                    p = F(1, 4) if bits[2] == bits[0] else F(0)
                else:
                    p = F(1, 2 ** k)
                if p:
                    law[bits] = p
            out[name] = law
        return out

    def units(k, law):
        for v0 in (0, 1):
            for v1 in range(k):
                for r, p in law.items():
                    yield (v0, v1, r), F(1, 2) * F(1, k) * p

    def ev(u, sub):
        v0, v1, r = u
        x1 = sub.get(1, v1)
        return {0: sub.get(0, v0), 1: x1, 2: sub.get(2, r[x1])}

    def pr(k, law, events):
        return sum((p for u, p in units(k, law)
                    if all(ev(u, dict(s))[v] == x for (v, s, x) in events)), F(0))

    for k in (2, 3):
        ms = models(k)
        # P*: every intervention on a set X of observed vertices, every value of X, every value
        # of the observed vertices
        vals = {0: (0, 1), 1: tuple(range(k)), 2: (0, 1)}
        same = True
        for X in itertools.chain.from_iterable(itertools.combinations(range(3), n)
                                               for n in range(4)):
            for xs in itertools.product(*(vals[v] for v in X)):
                sub = tuple(zip(X, xs))
                for vs in itertools.product(*(vals[v] for v in range(3))):
                    evs = [(v, sub, vs[v]) for v in range(3)]
                    if pr(k, ms['A'], evs) != pr(k, ms['B'], evs):
                        same = False
        pos = all(pr(k, m, [(v, (), vs[v]) for v in range(3)]) > 0
                  for m in ms.values()
                  for vs in itertools.product(*(vals[v] for v in range(3))))
        res = []
        for name in ('A', 'B'):
            pd = pr(k, ms[name], d2)
            res.append((name, pd, pr(k, ms[name], g2 + d2) / pd))
        print(f'    V1 with {k} values: same P* {same}, positive observed law {pos}, '
              + ', '.join(f'P_{n}(delta) = {pd}, P_{n}(gamma | delta) = {c}' for n, pd, c in res))


def main():
    ex = part_a()
    part_b(ex)


if __name__ == '__main__':
    main()
