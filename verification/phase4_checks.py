#!/usr/bin/env python3
"""Numerical checks for docs/design-phase4.md (counterfactuals).

Exact rational arithmetic (fractions.Fraction) throughout. Models are finite structural
causal models on small ADMGs: every observed vertex v has a private noise eps_v and every
bidirected edge e has a shared latent U_e; all observed values are binary.

Checks (numbered as in the note):
  D1  kernels do not determine counterfactuals (X -> Y, two couplings, PNS).
  D2  Galles-Pearl: composition, effectiveness, reversibility, pointwise in random models.
  D3  coupling invariance: P(gamma) under three couplings of the same kernels, against the
      structural criterion "at most one live class per vertex in the counterfactual graph".
  D4  make-cg merges: merged copies agree pointwise on the event gamma.
  D5  ID* (ctf-factor reading of line 6, minimized subscripts) and ctfID (Correa et al.
      specialised to P*): same decision, and both equal the direct P(gamma).
      Also: how often the literal readings fail (line 8 without minimization, line 6's
      subscript v(G') \\ s_i assigning two values to one variable).
  D6  IDC* readings: line 4 with and without the conditioning set, with and without the
      substitution in delta; soundness against direct P(gamma | delta), and order dependence.
  D7  Lemma 28 (zig-zag) parity models: agree on P*, differ on the query; with flip noise.

Run: python3 verification/phase4_checks.py [seed]   (about 40 seconds)
"""
import itertools
import random
import sys
from fractions import Fraction as F

# ---------------------------------------------------------------------------
# Graphs and models
# ---------------------------------------------------------------------------


class ADMG:
    def __init__(self, n, pa, bi):
        self.n = n
        self.pa = [tuple(sorted(p)) for p in pa]  # parents, all < v (topological order)
        self.bi = sorted(set(tuple(sorted(e)) for e in bi))
        self.ch = [[w for w in range(n) if v in self.pa[w]] for v in range(n)]

    def inc(self, v):
        return [i for i, e in enumerate(self.bi) if v in e]


def random_admg(rng, n, pdir=0.5, pbi=0.35):
    pa = [[u for u in range(v) if rng.random() < pdir] for v in range(n)]
    bi = [(a, b) for a in range(n) for b in range(a + 1, n) if rng.random() < pbi]
    return ADMG(n, pa, bi)


def rand_dist(rng, k):
    w = [rng.randint(1, 4) for _ in range(k)]
    s = sum(w)
    return [F(x, s) for x in w]


class SCM:
    """f[v][(pa values, eps_v, U values of incident edges)] in {0,1}."""

    def __init__(self, G, rng, keps=3, ku=2):
        self.G = G
        self.peps = [rand_dist(rng, keps) for _ in range(G.n)]
        self.pu = [rand_dist(rng, ku) for _ in G.bi]
        self.f = []
        for v in range(G.n):
            tab = {}
            for pv in itertools.product((0, 1), repeat=len(G.pa[v])):
                for e in range(keps):
                    for us in itertools.product(range(ku), repeat=len(G.inc(v))):
                        tab[(pv, e, us)] = rng.randint(0, 1)
            self.f.append(tab)
        self.configs = []
        for eps in itertools.product(*[range(len(p)) for p in self.peps]):
            pe = F(1)
            for v, e in enumerate(eps):
                pe *= self.peps[v][e]
            for us in itertools.product(*[range(len(p)) for p in self.pu]):
                pu = pe
                for i, u in enumerate(us):
                    pu *= self.pu[i][u]
                self.configs.append((eps, us, pu))
        self._cache = {}

    def arg(self, v, vals, us):
        G = self.G
        return (tuple(vals[p] for p in G.pa[v]), tuple(us[i] for i in G.inc(v)))

    def evaluate(self, ci, sub):
        key = (ci, sub)
        if key in self._cache:
            return self._cache[key]
        eps, us, _ = self.configs[ci]
        sd = dict(sub)
        vals = []
        for v in range(self.G.n):
            if v in sd:
                vals.append(sd[v])
            else:
                pv, uv = self.arg(v, vals, us)
                vals.append(self.f[v][(pv, eps[v], uv)])
        self._cache[key] = vals
        return vals

    def prob(self, events):
        """Direct P(conjunction of events (v, sub, val))."""
        tot = F(0)
        for ci, (_, _, p) in enumerate(self.configs):
            if all(self.evaluate(ci, sub)[v] == val for (v, sub, val) in events):
                tot += p
        return tot

    def pstar(self, x, y):
        """P_x(Y = y): x, y dicts."""
        sub = tuple(sorted(x.items()))
        return self.prob([(v, sub, val) for v, val in y.items()])


def S(d):
    return tuple(sorted(d.items()))


# ---------------------------------------------------------------------------
# Graph helpers
# ---------------------------------------------------------------------------


def minimize(G, v, sub):
    """Correa et al. Lemma 2: keep X ∩ An_{G_{bar X}}(v)."""
    sd = dict(sub)
    X = set(sd)
    seen, stack = {v}, [v]
    while stack:
        w = stack.pop()
        if w in X and w != v:
            continue  # incoming edges of X are cut
        if w in X and w == v:
            continue
        for p in G.pa[w]:
            if p not in seen:
                seen.add(p)
                stack.append(p)
    return S({z: sd[z] for z in X if z in seen})


def anc_cut_out(G, v, X):
    """An_{G_{underline X}}(v): ancestors of v avoiding edges out of X."""
    seen, stack = {v}, [v]
    while stack:
        w = stack.pop()
        for p in G.pa[w]:
            if p in X:
                continue
            if p not in seen:
                seen.add(p)
                stack.append(p)
    return seen


def dsep(nodes, edges, A, B, C):
    """d-separation in a DAG given as node list and directed edge list, by moralization."""
    par = {x: set() for x in nodes}
    for a, b in edges:
        par[b].add(a)
    anc = set()
    stack = list(A | B | C)
    while stack:
        w = stack.pop()
        if w in anc:
            continue
        anc.add(w)
        stack.extend(par[w])
    adj = {x: set() for x in anc}
    for b in anc:
        ps = [p for p in par[b] if p in anc]
        for p in ps:
            adj[p].add(b)
            adj[b].add(p)
        for p, q in itertools.combinations(ps, 2):
            adj[p].add(q)
            adj[q].add(p)
    seen = set(A)
    stack = list(A)
    while stack:
        w = stack.pop()
        if w in B:
            return False
        for x in adj[w]:
            if x not in seen and x not in C:
                seen.add(x)
                stack.append(x)
    return True


# ---------------------------------------------------------------------------
# make-cg (Shpitser and Pearl, JMLR 2008, Fig. 10)
# ---------------------------------------------------------------------------


class CG:
    pass


def make_cg(G, events):
    worlds = sorted(set(sub for (_, sub, _) in events))
    if not worlds:
        worlds = [()]
    par = {}

    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x

    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb:
            par[rb] = ra

    val = {}
    fixed = {}
    for v in range(G.n):
        for w in worlds:
            par[(v, w)] = (v, w)
            fixed[(v, w)] = v in dict(w)
    for v in range(G.n):
        # constants: fixed copies with the same value are one node
        fx = [(v, w) for w in worlds if fixed[(v, w)]]
        for a, b in itertools.combinations(fx, 2):
            if dict(a[1])[v] == dict(b[1])[v]:
                union(a, b)
        for c in fx:
            val[find(c)] = dict(c[1])[v]
        rnd = [(v, w) for w in worlds if not fixed[(v, w)]]
        for a, b in itertools.combinations(rnd, 2):
            ok = True
            for p in G.pa[v]:
                ca, cb = find((p, a[1])), find((p, b[1]))
                if ca == cb:
                    continue
                if val.get(ca) is not None and val.get(ca) == val.get(cb):
                    continue
                ok = False
                break
            if ok:
                union(a, b)
        for (u, sub, x) in events:
            if u != v:
                continue
            r = find((v, sub))
            if r in val and val[r] != x:
                return None  # INCONSISTENT
            val[r] = x
    cg = CG()
    cg.find = find
    cg.val = val
    cg.fixed = {find(c): fixed[c] for c in par}
    members = {}
    for c in par:
        members.setdefault(find(c), []).append(c)
    cg.members = members
    cg.var = {r: r[0] for r in members}
    # parents: prefer a random parent class
    cg.parents = {}
    for r, mem in members.items():
        v = r[0]
        if cg.fixed[r]:
            cg.parents[r] = {}
            continue
        ps = {}
        for p in G.pa[v]:
            cands = [find((p, w)) for (_, w) in mem]
            rnd = [c for c in cands if not cg.fixed[c]]
            ps[p] = rnd[0] if rnd else cands[0]
        cg.parents[r] = ps
    targets = set(find((v, sub)) for (v, sub, _) in events)
    an, stack = set(), list(targets)
    while stack:
        w = stack.pop()
        if w in an:
            continue
        an.add(w)
        stack.extend(cg.parents[w].values())
    cg.an = an
    cg.rand = sorted(r for r in an if not cg.fixed[r])
    cg.targets = targets
    return cg


def cg_components(G, cg, nodes):
    par = {r: r for r in nodes}

    def find(x):
        while par[x] != x:
            x = par[x]
        return x

    for a, b in itertools.combinations(nodes, 2):
        va, vb = cg.var[a], cg.var[b]
        if va == vb or tuple(sorted((va, vb))) in G.bi:
            ra, rb = find(a), find(b)
            if ra != rb:
                par[rb] = ra
    comps = {}
    for r in nodes:
        comps.setdefault(find(r), []).append(r)
    return list(comps.values())


# ---------------------------------------------------------------------------
# ID* (Shpitser and Pearl), readings made explicit
# ---------------------------------------------------------------------------


class Fail(Exception):
    pass


class IllFormed(Exception):
    pass


def idstar(G, events, M, minim=True, literal6=False, stats=None):
    """Returns P(gamma) computed from P* of M, raises Fail on FAIL.

    minim:    minimize subscripts (Correa Lemma 2; Tikka's remark) before line 8.
    literal6: build line-6 events with subscript v(G') minus s_i (raise IllFormed when a
              variable gets two values); otherwise use the parents (ctf-factor) reading.
    """
    ev = []
    for (v, sub, x) in events:
        if minim:
            sub = minimize(G, v, sub)
        sd = dict(sub)
        if v in sd:
            if sd[v] != x:
                return F(0)  # line 2
            continue  # line 3
        ev.append((v, sub, x))
    ev = sorted(set(ev))
    if not ev:
        return F(1)  # line 1
    cg = make_cg(G, ev)
    if cg is None:
        return F(0)  # line 5
    R = cg.rand
    summed = [r for r in R if r not in cg.val]
    comps = cg_components(G, cg, R)
    if len(comps) > 1 or summed:
        total = F(0)
        for vals in itertools.product((0, 1), repeat=len(summed)):
            value = dict(cg.val)
            value.update(zip(summed, vals))
            term = F(1)
            for Si in comps:
                sub_ev = []
                for r in Si:
                    v = cg.var[r]
                    if literal6:
                        rest = {}
                        for o in R:
                            if o in Si:
                                continue
                            u = cg.var[o]
                            if u in rest and rest[u] != value[o]:
                                raise IllFormed()
                            rest[u] = value[o]
                        sd = dict(cg.members[r][0][1])
                        for u, x in rest.items():
                            if u in sd and sd[u] != x:
                                raise IllFormed()
                            sd[u] = x
                        sub_ev.append((v, S(sd), value[r]))
                    else:
                        sd = {p: value[c] for p, c in cg.parents[r].items()}
                        sub_ev.append((v, S(sd), value[r]))
                term *= idstar(G, sub_ev, M, minim, literal6, stats)
            total += term
        return total
    # lines 7-9: one c-component, every node has a value
    Sset = comps[0]
    sub_events = []
    for r in Sset:
        v = cg.var[r]
        if minim:
            sd = {p: cg.val[c] for p, c in cg.parents[r].items()}
        else:
            # the subscripts as they stand in the events (no minimization)
            sds = [dict(w) for (_, w) in cg.members[r] if (v, w, cg.val[r]) in set(ev)]
            sd = sds[0] if sds else dict(cg.members[r][0][1])
        sub_events.append((v, sd, cg.val[r]))
    seen = {}
    fromsub = {}
    for (v, sd, x) in sub_events:
        seen.setdefault(v, set()).add(x)
        for u, y in sd.items():
            seen.setdefault(u, set()).add(y)
            fromsub.setdefault(u, set()).add(y)
    for u in seen:
        if u in fromsub and len(seen[u]) > 1:
            raise Fail()  # line 8
    ys = {v: x for (v, _, x) in sub_events}
    xs = {}
    for (_, sd, _) in sub_events:
        xs.update({u: y for u, y in sd.items() if u not in ys})
    return M.pstar(xs, ys)


# ---------------------------------------------------------------------------
# ctfID specialised to P* (Correa, Lee and Bareinboim 2021, Alg. 1 and Thm. 3)
# ---------------------------------------------------------------------------


def ctfid(G, events, M):
    ev = {}
    for (v, sub, x) in events:
        sub = minimize(G, v, sub)
        sd = dict(sub)
        if v in sd:
            if sd[v] != x:
                return F(0)
            continue
        if (v, sub) in ev and ev[(v, sub)] != x:
            return F(0)
        ev[(v, sub)] = x
    if not ev:
        return F(1)
    W = set()
    for (v, sub) in ev:
        X = set(dict(sub))
        for w in anc_cut_out(G, v, X):
            W.add((w, minimize(G, w, sub)))
    W = sorted(W)
    summed = [w for w in W if w not in ev]
    verts = sorted(set(w for (w, _) in W))
    # c-components of G[V(W*)]
    par = {v: v for v in verts}

    def find(x):
        while par[x] != x:
            x = par[x]
        return x

    for (a, b) in G.bi:
        if a in par and b in par:
            par[find(b)] = find(a)
    total = F(0)
    for vals in itertools.product((0, 1), repeat=len(summed)):
        value = dict(ev)
        value.update(zip(summed, vals))
        factor = {}
        zero = False
        for (w, t) in W:
            td = dict(t)
            pa = {}
            for p in G.pa[w]:
                pa[p] = td[p] if p in td else value[(p, minimize(G, p, t))]
            key = (w, S(pa))
            if key in factor and factor[key] != value[(w, t)]:
                zero = True
                break
            factor[key] = value[(w, t)]
        if zero:
            continue
        comps = {}
        for (w, pa), x in factor.items():
            comps.setdefault(find(w), []).append((w, dict(pa), x))
        term = F(1)
        for C in comps.values():
            cv = {}
            for (w, pa, x) in C:
                cv.setdefault(w, set()).add(x)
            subs = {}
            for (w, pa, x) in C:
                for t, y in pa.items():
                    subs.setdefault(t, set()).add(y)
            for t, ys in subs.items():
                if len(ys) > 1:
                    raise Fail()  # Def. 6 (ii)
                if t in cv and (cv[t] | ys) != ys:
                    raise Fail()  # Def. 6 (i)
            xs = {t: next(iter(ys)) for t, ys in subs.items() if t not in cv}
            ys = {w: next(iter(s)) for w, s in cv.items()}
            if any(len(s) > 1 for s in cv.values()):
                term = F(0)
                break
            term *= M.pstar(xs, ys)
        total += term
    return total


# ---------------------------------------------------------------------------
# IDC* (JMLR Fig. 12), with the readings of line 4 made explicit
# ---------------------------------------------------------------------------


def cg_dag(G, cg):
    nodes = list(cg.an)
    edges = []
    for r in cg.an:
        for c in cg.parents[r].values():
            edges.append((c, r))
    for v in range(G.n):
        rs = [r for r in cg.rand if cg.var[r] == v]
        if len(rs) > 1:
            e = ('eps', v)
            nodes.append(e)
            edges += [(e, r) for r in rs]
    for (a, b) in G.bi:
        rs = [r for r in cg.rand if cg.var[r] in (a, b)]
        if len(rs) > 1:
            e = ('U', a, b)
            nodes.append(e)
            edges += [(e, r) for r in rs]
    return nodes, edges


def descendants(cg, c):
    out, stack = set(), [c]
    while stack:
        w = stack.pop()
        for r in cg.an:
            if r not in out and w in cg.parents[r].values():
                out.add(r)
                stack.append(r)
    return out


def idcstar(G, gamma, delta, M, cond=True, subst=True, rng=None, trace=None):
    if M.prob(delta) == 0:
        return 'UNDEFINED'
    cg = make_cg(G, gamma + delta)
    if cg is None:
        return F(0)
    gcls = set(cg.find((v, s)) for (v, s, _) in gamma)
    dlist = list(delta)
    if rng is not None:
        rng.shuffle(dlist)
    nodes, edges = cg_dag(G, cg)
    for (v, s, x) in dlist:
        c = cg.find((v, s))
        if c in gcls:
            continue
        e2 = [(a, b) for (a, b) in edges if a != c]
        C = set(cg.find((u, t)) for (u, t, _) in delta) - {c} if cond else set()
        if dsep(nodes, e2, {c}, gcls, C):
            de = descendants(cg, c)
            ng = []
            for (u, t, y) in gamma:
                if cg.find((u, t)) in de:
                    td = dict(t)
                    td[v] = x
                    t = S(td)
                ng.append((u, t, y))
            nd = []
            for (u, t, y) in delta:
                if cg.find((u, t)) == c:
                    continue
                if subst and cg.find((u, t)) in de:
                    td = dict(t)
                    td[v] = x
                    t = S(td)
                nd.append((u, t, y))
            if trace is not None:
                trace.append((v, s, x))
            return idcstar(G, ng, nd, M, cond, subst, rng, trace)
    num = ctfid(G, gamma + delta, M)
    den = F(0)
    for ys in itertools.product((0, 1), repeat=len(gamma)):
        g2 = [(v, s, y) for (v, s, _), y in zip(gamma, ys)]
        den += ctfid(G, g2 + delta, M)
    if den == 0:
        return 'UNDEFINED'
    return num / den


# ---------------------------------------------------------------------------
# Couplings (D3)
# ---------------------------------------------------------------------------


def prob_coupling(M, events, coupling):
    """P(gamma) when each vertex's response functions are coupled by `coupling`
    ('orig', 'indep', 'como'); the kernels (one-argument marginals) are those of M."""
    G = M.G
    worlds = sorted(set(sub for (_, sub, _) in events))
    evs = {}
    for (v, sub, x) in events:
        evs.setdefault(v, []).append((sub, x))
    total = F(0)
    for us in itertools.product(*[range(len(p)) for p in M.pu]):
        pu = F(1)
        for i, u in enumerate(us):
            pu *= M.pu[i][u]

        def marg(v, a):  # P(R_v(a) = 1)
            pv, uv = a
            return sum((M.peps[v][e] for e in range(len(M.peps[v]))
                        if M.f[v][(pv, e, uv)] == 1), F(0))

        def joint(v, args, vals):
            if coupling == 'orig':
                return sum((M.peps[v][e] for e in range(len(M.peps[v]))
                            if all(M.f[v][(a[0], e, a[1])] == x for a, x in zip(args, vals))), F(0))
            if coupling == 'indep':
                p = F(1)
                for a, x in zip(args, vals):
                    q = marg(v, a)
                    p *= q if x == 1 else 1 - q
                return p
            lo, hi = F(0), F(1)
            for a, x in zip(args, vals):
                q = marg(v, a)
                if x == 1:
                    hi = min(hi, q)
                else:
                    lo = max(lo, q)
            return max(F(0), hi - lo)

        def rec(v, state, p):
            nonlocal total
            if p == 0:
                return
            if v == G.n:
                total += p
                return
            argw = {}
            for w in worlds:
                wd = dict(w)
                if v in wd:
                    continue
                vals = {u: state[(u, w)] for u in range(v)}
                argw[w] = (tuple(vals[q] for q in G.pa[v]), tuple(us[i] for i in G.inc(v)))
            args = sorted(set(argw.values()))
            for vals in itertools.product((0, 1), repeat=len(args)):
                amap = dict(zip(args, vals))
                ns = dict(state)
                for w in worlds:
                    wd = dict(w)
                    ns[(v, w)] = wd[v] if v in wd else amap[argw[w]]
                if any(ns[(v, sub)] != x for (sub, x) in evs.get(v, [])):
                    continue
                rec(v + 1, ns, p * joint(v, args, vals) if args else p)

        rec(0, {}, pu)
    return total


def live_criterion(G, events):
    cg = make_cg(G, events)
    if cg is None:
        return True
    cnt = {}
    for r in cg.rand:
        cnt[cg.var[r]] = cnt.get(cg.var[r], 0) + 1
    return all(c <= 1 for c in cnt.values())


# ---------------------------------------------------------------------------
# Random queries
# ---------------------------------------------------------------------------


def random_event(rng, G):
    v = rng.randrange(G.n)
    k = rng.choice([0, 0, 1, 1, 2])
    others = [u for u in range(G.n) if u != v]
    X = rng.sample(others, min(k, len(others)))
    return (v, S({x: rng.randint(0, 1) for x in X}), rng.randint(0, 1))


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 20261204
    rng = random.Random(seed)
    print(f"phase-4 checks, seed {seed}")

    # D1 ------------------------------------------------------------------
    G = ADMG(2, [[], [0]], [])
    A = SCM(G, random.Random(1), keps=2)
    B = SCM(G, random.Random(1), keps=2)
    for M_, flip in ((A, False), (B, True)):
        M_.peps = [[F(1, 2), F(1, 2)], [F(1, 2), F(1, 2)]]
        M_.f[0] = {((), e, ()): e for e in range(2)}
        M_.f[1] = {((x,), e, ()): (x ^ e if flip else e) for x in (0, 1) for e in range(2)}
    for M_ in (A, B):
        M_.configs = [((e0, e1), (), F(1, 4)) for e0 in (0, 1) for e1 in (0, 1)]
        M_._cache = {}
    kernA = [A.pstar({0: x}, {1: 1}) for x in (0, 1)]
    kernB = [B.pstar({0: x}, {1: 1}) for x in (0, 1)]
    pns = [M_.prob([(1, S({0: 1}), 1), (1, S({0: 0}), 0)]) for M_ in (A, B)]
    print(f"D1 kernels P(y=1|do x) A={kernA} B={kernB}; PNS A={pns[0]} B={pns[1]}")
    assert kernA == kernB and pns[0] != pns[1]

    # D2 ------------------------------------------------------------------
    n_ax = 0
    for _ in range(40):
        n = rng.randint(3, 4)
        G = random_admg(rng, n)
        M = SCM(G, rng)
        for ci in rng.sample(range(len(M.configs)), min(60, len(M.configs))):
            for X in itertools.chain.from_iterable(itertools.combinations(range(n), k) for k in range(3)):
                for xv in itertools.product((0, 1), repeat=len(X)):
                    x = dict(zip(X, xv))
                    base = M.evaluate(ci, S(x))
                    for Wv in range(n):
                        if Wv in x:
                            continue
                        wval = base[Wv]
                        xw = dict(x)
                        xw[Wv] = wval
                        assert M.evaluate(ci, S(xw)) == base  # composition
                        for Y in range(n):
                            if Y in x or Y == Wv:
                                continue
                            for y in (0, 1):
                                xy = dict(x)
                                xy[Y] = y
                                # reversibility: Y_{xw}=y and W_{xy}=w imply Y_x=y
                                if M.evaluate(ci, S(xw))[Y] == y and M.evaluate(ci, S(xy))[Wv] == wval:
                                    assert base[Y] == y
                                n_ax += 1
                    for v in x:
                        assert base[v] == x[v]  # effectiveness
    print(f"D2 composition, effectiveness, reversibility: {n_ax} reversibility instances, no failure")

    # D3-D5 ---------------------------------------------------------------
    stats = dict(cases=0, ident=0, fail=0, agree=0, inv_pred=0, inv_ok=0, inv_neg=0,
                 inv_neg_differs=0, id_but_not_pred=0, nomin_false_fail=0,
                 literal6_illformed=0, literal6_cases=0, merges=0, fail_witness=0, literal6_illformed_ident=0)
    for it in range(400):
        n = rng.randint(3, 4)
        G = random_admg(rng, n)
        M = SCM(G, rng)
        for _ in range(6):
            k = rng.randint(1, 3)
            gamma = sorted(set(random_event(rng, G) for _ in range(k)))
            direct = M.prob(gamma)
            stats['cases'] += 1
            # D4: merged copies agree pointwise on the event
            cg = make_cg(G, [e for e in gamma if e[0] not in dict(e[1])])
            if cg is not None:
                for r, mem in cg.members.items():
                    if cg.fixed[r] or len(mem) < 2:
                        continue
                    for ci in range(len(M.configs)):
                        if all(M.evaluate(ci, s)[v] == x for (v, s, x) in gamma):
                            vals = set(M.evaluate(ci, w)[v] for (v, w) in mem)
                            assert len(vals) == 1, ('merge', G.pa, G.bi, gamma, mem)
                    stats['merges'] += 1
            # D5
            try:
                a = ctfid(G, gamma, M)
                ok_c = True
            except Fail:
                ok_c = False
            try:
                b = idstar(G, gamma, M)
                ok_i = True
            except Fail:
                ok_i = False
            assert ok_c == ok_i, ('decision', G.pa, G.bi, gamma)
            if ok_c:
                assert a == direct and b == direct, ('value', G.pa, G.bi, gamma, a, b, direct)
                stats['ident'] += 1
                try:
                    idstar(G, gamma, M, minim=False)
                except Fail:
                    stats['nomin_false_fail'] += 1
            else:
                stats['fail'] += 1
                vals_w = [prob_coupling(M, gamma, c) for c in ('orig', 'indep', 'como')]
                if len(set(vals_w)) > 1:
                    stats['fail_witness'] += 1
            try:
                stats['literal6_cases'] += 1
                idstar(G, gamma, M, literal6=True)
            except IllFormed:
                stats['literal6_illformed'] += 1
                if ok_c:
                    stats['literal6_illformed_ident'] += 1
            except Fail:
                pass
            # D3
            pred = live_criterion(G, gamma)
            vals = [prob_coupling(M, gamma, c) for c in ('orig', 'indep', 'como')]
            assert vals[0] == direct, ('coupling orig', vals[0], direct)
            if pred:
                stats['inv_pred'] += 1
                assert vals[0] == vals[1] == vals[2], ('invariance', G.pa, G.bi, gamma, vals)
                stats['inv_ok'] += 1
            else:
                stats['inv_neg'] += 1
                if len(set(vals)) > 1:
                    stats['inv_neg_differs'] += 1
            if ok_c and not pred:
                stats['id_but_not_pred'] += 1
    print("D3 coupling invariance: criterion holds in {inv_pred} cases, all invariant ({inv_ok}); "
          "criterion fails in {inv_neg}, couplings differ in {inv_neg_differs}".format(**stats))
    print("D4 make-cg: {merges} merged classes checked pointwise on the event, no failure".format(**stats))
    print("D5 ID* vs ctfID on {cases} queries: {ident} identified (equal to the direct value), "
          "{fail} FAIL, same decision every time; ID* without minimization fails on "
          "{nomin_false_fail} identifiable queries; literal line-6 subscripts ill-formed in "
          "{literal6_illformed} of {literal6_cases} ({literal6_illformed_ident} of them identifiable); identified but criterion fails: "
          "{id_but_not_pred}; FAIL cases where a change of coupling alone changes P(gamma) "
          "(a witness of non-identifiability): {fail_witness} of {fail}".format(**stats))

    # D5a: G1, X -> Z -> Y, X <-> Y, P(y_{x,z}, x')
    G = ADMG(3, [[], [0], [1]], [(0, 2)])
    M = SCM(G, random.Random(3))
    g = [(2, S({0: 1, 1: 1}), 1), (0, (), 0)]
    try:
        lit = idstar(G, g, M, minim=False)
    except Fail:
        lit = 'FAIL'
    print(f"D5a G1 X->Z->Y, X<->Y, P(y_xz, x'): direct {M.prob(g)}, ID* minimized {idstar(G, g, M)}, "
          f"ID* unminimized {lit}")
    # D5b: G2, X -> W -> Y, X <-> Y, P(x', y_x)
    G = ADMG(3, [[], [0], [1]], [(0, 2)])
    M = SCM(G, random.Random(5))
    g = [(0, (), 0), (2, S({0: 1}), 1)]
    try:
        lit = idstar(G, g, M, literal6=True)
    except IllFormed:
        lit = 'ill-formed'
    except Fail:
        lit = 'FAIL'
    front = sum((M.pstar({0: 1}, {1: w}) * M.pstar({1: w}, {0: 0, 2: 1}) for w in (0, 1)), F(0))
    print(f"D5b G2 X->W->Y, X<->Y, P(x', y_x): direct {M.prob(g)}, parents reading {idstar(G, g, M)}, "
          f"sum_w P_x(w) P_w(x', y) = {front}, literal line 6 {lit}")

    # D6 ------------------------------------------------------------------
    res = {}
    order_dep = 0
    order_cases = 0
    examples = {}
    for it in range(250):
        n = rng.randint(3, 4)
        G = random_admg(rng, n)
        M = SCM(G, rng)
        for _ in range(5):
            gamma = sorted(set(random_event(rng, G) for _ in range(rng.randint(1, 2))))
            delta = sorted(set(random_event(rng, G) for _ in range(rng.randint(1, 3))))
            pd = M.prob(delta)
            if pd == 0:
                continue
            truth = M.prob(gamma + delta) / pd
            for cond in (False, True):
                for subst in (False, True):
                    key = (cond, subst)
                    r = res.setdefault(key, dict(n=0, wrong=0, fail=0))
                    r['n'] += 1
                    try:
                        out = idcstar(G, gamma, delta, M, cond, subst)
                    except Fail:
                        r['fail'] += 1
                        continue
                    if out != truth:
                        r['wrong'] += 1
                        examples.setdefault(key, (G.pa, G.bi, gamma, delta, out, truth))
            outs = set()
            for k2 in range(4):
                try:
                    outs.add(idcstar(G, gamma, delta, M, True, True, random.Random(k2)))
                except Fail:
                    outs.add('FAIL')
            order_cases += 1
            if len(outs) > 1:
                order_dep += 1
    for key in sorted(res):
        r = res[key]
        print(f"D6 IDC* cond={key[0]} subst={key[1]}: {r['n']} queries, {r['wrong']} wrong values, {r['fail']} FAIL")
        if key in examples:
            print("   first wrong:", examples[key])
    print(f"D6 order dependence (cond, subst, 4 move orders): {order_dep} of {order_cases}")

    # hand-built examples for the two readings of line 4
    # (a) Z <-> C <-> Y, query P(y | z, c): unconditional test moves z wrongly
    G = ADMG(3, [[], [], []], [(0, 1), (1, 2)])
    M = SCM(G, random.Random(7))
    g, d = [(2, (), 1)], [(0, (), 1), (1, (), 1)]
    tr = []
    out_a = idcstar(G, g, d, M, cond=False, subst=True, trace=tr)
    truth = M.prob(g + d) / M.prob(d)
    print(f"D6a Z<->C<->Y, P(y|z,c): unconditional line 4 gives {out_a}, truth {truth}, moves {tr}")
    # (b) D -> Z -> Y, query P(y | d, z) with d moved first: no substitution in delta
    G = ADMG(3, [[], [0], [1]], [])
    g, d = [(2, (), 1)], [(0, (), 1), (1, (), 0)]
    for sd in range(11, 200):
        M = SCM(G, random.Random(sd))
        if M.prob(d) > 0 and 0 < M.prob(g + d) / M.prob(d) < 1:
            break
    truth = M.prob(g + d) / M.prob(d)
    for subst in (False, True):
        try:
            out = idcstar(G, g, d, M, cond=True, subst=subst)
        except Fail:
            out = 'FAIL'
        print(f"D6b D->Z->Y, P(y|d,z), d moved first, subst={subst}: {out}, truth {truth}")

    # D7 ------------------------------------------------------------------
    for k in range(0, 3):
        for flip in (F(0), F(1, 10)):
            # vertices: X=0, Y=1, W_1..W_k, Z; bidirected chain Y <-> W1 <-> ... <-> Z
            n = 3 + k
            Xv, Yv, Zv = 0, 1, n - 1
            Ws = list(range(2, 2 + k))
            pa = [[] for _ in range(n)]
            pa[Yv] = [Xv]
            pa[Zv] = [Xv]
            chain = [Yv] + Ws + [Zv]
            bi = list(zip(chain, chain[1:]))
            G = ADMG(n, pa, bi)
            models = []
            for ignoreX in (False, True):
                M = SCM(G, random.Random(0), keps=2, ku=2)
                M.pu = [[F(1, 2), F(1, 2)] for _ in G.bi]
                M.peps = [[F(1, 2), F(1, 2)] if v == Xv else [1 - flip, flip] for v in range(n)]
                for v in range(n):
                    tab = {}
                    for key in M.f[v]:
                        pv, e, uv = key
                        pvals = [] if (ignoreX and v in (Yv, Zv)) else list(pv)
                        if v == Xv:
                            tab[key] = e
                        else:
                            tab[key] = (sum(pvals) + sum(uv) + e) % 2
                    M.f[v] = tab
                M.configs = []
                for eps in itertools.product((0, 1), repeat=n):
                    pe = F(1)
                    for v, e in enumerate(eps):
                        pe *= M.peps[v][e]
                    for us in itertools.product((0, 1), repeat=len(G.bi)):
                        if pe * F(1, 2 ** len(G.bi)) == 0:
                            continue
                        M.configs.append((eps, us, pe * F(1, 2 ** len(G.bi))))
                M._cache = {}
                models.append(M)
            agree = True
            for X in itertools.chain.from_iterable(itertools.combinations(range(n), r) for r in range(n + 1)):
                for xv in itertools.product((0, 1), repeat=len(X)):
                    x = dict(zip(X, xv))
                    rest = [v for v in range(n) if v not in x]
                    for yv in itertools.product((0, 1), repeat=len(rest)):
                        y = dict(zip(rest, yv))
                        if models[0].pstar(x, y) != models[1].pstar(x, y):
                            agree = False
            diff = False
            for vals in itertools.product((0, 1), repeat=k + 2):
                q = [(Yv, S({Xv: 1}), vals[0])] + [(w, (), b) for w, b in zip(Ws, vals[1:-1])] + \
                    [(Zv, S({Xv: 0}), vals[-1])]
                if models[0].prob(q) != models[1].prob(q):
                    diff = True
            print(f"D7 zig-zag k={k} flip={flip}: agree on P* {agree}, differ on P(y_x, w, z_x') {diff}")
            assert agree and diff


if __name__ == '__main__':
    main()
