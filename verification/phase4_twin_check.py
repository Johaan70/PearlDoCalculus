"""Phase 4, D8 (docs/design-phase4.md, Progress v4.358): IDC* line 4 on the merged
counterfactual graph (D6's reading, phase4_checks.py) against line 4 on the unmerged twin
graph of Ctf/Twin.lean (copies with minimized subscripts, one response node per vertex,
one node per bidirected edge). Both readings test d-separation given the rest of delta and
substitute the subscript in gamma and delta (the repair G4).

Usage: python3 -I verification/phase4_twin_check.py verification [seed] [graphs]
Counts: both succeed, only the merged reading succeeds (m_only), only the twin reading
(t_only), neither; and wrong values of each against the true conditional."""
import sys, random, itertools
sys.path.insert(0, sys.argv[1])
import phase4_checks as P
from fractions import Fraction as F

def norm(G, events):
    out = []
    for (v, s, x) in events:
        sd = dict(s)
        if v in sd:
            if sd[v] != x:
                return None
            continue
        out.append((v, P.minimize(G, v, s), x))
    return out

def copy_graph(G, events):
    nodes, par = set(), {}
    stack = [(v, s) for (v, s, _) in events]
    while stack:
        c = stack.pop()
        if c in nodes:
            continue
        nodes.add(c)
        v, s = c
        sd = dict(s)
        ps = []
        for p in G.pa[v]:
            if p in sd:
                continue
            pc = (p, P.minimize(G, p, s))
            ps.append(pc)
            stack.append(pc)
        par[c] = ps
    edges = [(p, c) for c in nodes for p in par[c]]
    allnodes = list(nodes)
    for v in range(G.n):
        cs = [c for c in nodes if c[0] == v]
        if len(cs) > 1:
            allnodes.append(('eps', v))
            edges += [(('eps', v), c) for c in cs]
    for (a, b) in G.bi:
        cs = [c for c in nodes if c[0] in (a, b)]
        if len(cs) > 1:
            allnodes.append(('U', a, b))
            edges += [(('U', a, b), c) for c in cs]
    return nodes, par, allnodes, edges

def desc(nodes, par, c):
    out, stack = set(), [c]
    while stack:
        w = stack.pop()
        for r in nodes:
            if r not in out and w in par[r]:
                out.add(r); stack.append(r)
    return out

def idc_twin(G, gamma, delta, M):
    if M.prob(delta) == 0:
        return 'UNDEFINED'
    g = norm(G, gamma)
    if g is None:
        return F(0)
    d = norm(G, delta)
    if P.make_cg(G, g + d) is None:
        return F(0)
    nodes, par, alln, edges = copy_graph(G, g + d)
    gcls = set((v, s) for (v, s, _) in g)
    for (v, s, x) in d:
        c = (v, s)
        if c in gcls:
            continue
        e2 = [(a, b) for (a, b) in edges if a != c]
        C = set((u, t) for (u, t, _) in d) - {c}
        if P.dsep(alln, e2, {c}, gcls, C):
            de = desc(nodes, par, c)
            ng = [(u, P.S({**dict(t), v: x}) if (u, t) in de else t, y) for (u, t, y) in g]
            nd = [(u, P.S({**dict(t), v: x}) if (u, t) in de else t, y) for (u, t, y) in d if (u, t) != c]
            return idc_twin(G, ng, nd, M)
    num = P.ctfid(G, g + d, M)
    den = F(0)
    for ys in itertools.product((0, 1), repeat=len(g)):
        g2 = [(v, s, y) for (v, s, _), y in zip(g, ys)]
        den += P.ctfid(G, g2 + d, M)
    if den == 0:
        return 'UNDEFINED'
    return num / den

rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 20261204)
st = dict(n=0, both=0, m_only=0, t_only=0, neither=0, wrong_m=0, wrong_t=0)
ex = []
for it in range(int(sys.argv[3]) if len(sys.argv) > 3 else 400):
    n = rng.randint(3, 4)
    G = P.random_admg(rng, n)
    M = P.SCM(G, rng)
    for _ in range(5):
        gamma = sorted(set(P.random_event(rng, G) for _ in range(rng.randint(1, 2))))
        delta = sorted(set(P.random_event(rng, G) for _ in range(rng.randint(1, 3))))
        pd = M.prob(delta)
        if pd == 0:
            continue
        truth = M.prob(gamma + delta) / pd
        st['n'] += 1
        try:
            om = P.idcstar(G, gamma, delta, M, True, True)
        except P.Fail:
            om = 'FAIL'
        try:
            ot = idc_twin(G, gamma, delta, M)
        except P.Fail:
            ot = 'FAIL'
        if om != 'FAIL' and om != truth: st['wrong_m'] += 1
        if ot != 'FAIL' and ot != truth:
            st['wrong_t'] += 1; ex.append(('wrong', G.pa, G.bi, gamma, delta, ot, truth))
        fm, ft = om == 'FAIL', ot == 'FAIL'
        key = 'neither' if fm and ft else 'both' if not fm and not ft else 'm_only' if not fm else 't_only'
        st[key] += 1
        if key in ('m_only', 't_only') and len(ex) < 8:
            ex.append((key, G.pa, G.bi, gamma, delta, om))
print(st)
for e in ex[:6]:
    print(e)
