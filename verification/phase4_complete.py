"""Phase 4, units M7 and M8: a prototype of the countermodels for the completeness of the
counterfactual check (docs/design-phase4.md, "Completeness by success bits").

The check is ported from PearlDoCalculus/Ctf/Check.lean definition by definition: the DAG
has the latents U as roots (one latent per bidirected edge), and qvars, keyEqN, cstW, veqW,
slotW, keyW, vars, comp, def6 and zeroQ follow the Lean text. For every random query on
which the check fails, the script builds the two models of the construction and checks:

  1. names: every variable of the check gets a name (its label, or a representative of
     its key class); two variables of a vertex with equal parent names have equal names;
  2. under all-success, every variable evaluates to its name and every event holds;
  3. the two models M0, M1 have the same law of the observed vertices under every
     intervention on observed vertices, at every value, including junk (P*);
  4. the query has probability 2^-m in one model and 0 in the other, where m is the number
     of edges of the chain.

The models. The value of an observed vertex is a name or junk (None). At an argument whose
observed parents carry the names of a key class of the vertex, the response is the class's
name if its success bit is 1 and junk if it is 0; at any other argument it is junk. Every
success bit is 1 except along a chain (W_0, tau_0), ..., (W_m, tau_m) of key classes: the
first and last are the two variables of a failed Definition 6 pair, consecutive ones share a
latent parent (or, if m = 1 and W_0 = W_1, the vertex's own randomness), and the vertices are
distinct (a shortest path). With edge bits y_0, ..., y_{m-1}, uniform and independent:
s_0 = y_0, s_i = y_{i-1} xor y_i, s_m = y_{m-1} xor c. The model Mc uses c.

Every failed Definition 6 pair of every tested query is used as a witness, not only the
first. Expected output: OK, with chains of length 1 (most of them through the vertex's own
randomness), 2 and 3.

Run: python3 verification/phase4_complete.py [iterations] [seed] [bidirected density]
(the recorded output, phase4_complete_output.txt, is `150 7 0.35` and `100 13 0.8`)
"""
import itertools
import random
import sys
from collections import Counter, deque


PBI = 0.35


class Graph:
    """Observed vertices 0..n-1 (parents < v); one latent per bidirected edge."""

    def __init__(self, n, pa_obs, bi):
        self.n = n
        self.U = list(range(n, n + len(bi)))
        self.N = n + len(bi)
        self.pa = [list(pa_obs[v]) for v in range(n)] + [[] for _ in bi]
        for i, (a, b) in enumerate(bi):
            self.pa[a].append(n + i)
            self.pa[b].append(n + i)
        self.Uset = set(self.U)

    def obs_pa(self, v):
        return [p for p in self.pa[v] if p not in self.Uset]


def random_graph(rng, n):
    pa = [[u for u in range(v) if rng.random() < 0.5] for v in range(n)]
    bi = [(a, b) for a in range(n) for b in range(a + 1, n) if rng.random() < PBI]
    return Graph(n, pa, bi)


def fz(d):
    return frozenset(d.items())


def anc_cut(G, X, v):
    seen, stack = {v}, [v]
    while stack:
        w = stack.pop()
        if w in X:
            continue
        for p in G.pa[w]:
            if p not in seen:
                seen.add(p)
                stack.append(p)
    return seen


def minimize(G, t, v):
    td = dict(t)
    A = anc_cut(G, set(td), v)
    return fz({u: c for u, c in td.items() if u in A})


class Check:
    def __init__(self, G, q):
        self.G, self.q = G, q
        self.qvars = [(v, minimize(G, fz(s), v), c) for (v, s, c) in q if v not in s]
        self.memo = {}
        self.top = G.N

    def cst(self, n, P, s, c):
        return any(x[0] == P and x[2] == c and (x[1] == s or self.key(n, P, s, x[1]))
                   for x in self.qvars)

    def veq(self, n, P, s, s2):
        return self.key(n, P, s, s2) or any(self.cst(n, P, s, x[2]) and self.cst(n, P, s2, x[2])
                                             for x in self.qvars)

    def slot(self, n, P, t, t2):
        td, t2d = dict(t), dict(t2)
        if P in td and P in t2d:
            return td[P] == t2d[P]
        if P in td:
            return self.cst(n, P, minimize(self.G, t2, P), td[P])
        if P in t2d:
            return self.cst(n, P, minimize(self.G, t, P), t2d[P])
        return self.veq(n, P, minimize(self.G, t, P), minimize(self.G, t2, P))

    def key(self, n, W, t, t2):
        """keyEqN n W t t2."""
        if n == 0:
            return False
        k = (n, W, t, t2)
        if k not in self.memo:
            self.memo[k] = all(self.slot(n - 1, P, t, t2) for P in self.G.obs_pa(W))
        return self.memo[k]

    def ktop(self, W, t, t2):
        return self.key(self.top, W, t, t2)

    def slot_var(self, P, t, s):
        td = dict(t)
        if P in td:
            return self.cst(self.top, P, s, td[P])
        return self.veq(self.top, P, minimize(self.G, t, P), s)

    def run(self):
        G = self.G
        vs = set()
        for (v, s, _) in self.qvars:
            sd = dict(s)
            for w in anc_cut(G, set(sd), v):
                if w not in G.Uset and w not in sd:
                    vs.add((w, minimize(G, s, w)))
        self.vars = sorted(vs, key=lambda k: (k[0], sorted(k[1])))
        self.verts = sorted(set(w for w, _ in self.vars))
        T = set(self.verts) | G.Uset
        self.compo = {}
        for W in self.verts:
            B = {W}
            changed = True
            while changed:
                changed = False
                for w in T:
                    if w in B:
                        continue
                    if any((b in G.Uset and b in G.pa[w]) or (w in G.Uset and w in G.pa[b]) for b in B):
                        B.add(w)
                        changed = True
            self.compo[W] = {w for w in B if w not in G.Uset}
        self.bads = []
        for k in self.vars:
            for k2 in self.vars:
                if k2[0] not in self.compo[k[0]]:
                    continue
                for P in G.obs_pa(k[0]):
                    if P in G.pa[k2[0]] and not self.slot(self.top, P, k[1], k2[1]):
                        self.bads.append(('D1', k, k2, P))
                if k2[0] in G.pa[k[0]] and not self.slot_var(k2[0], k[1], k2[1]):
                    self.bads.append(('D2', k, k2, None))
        z1 = any(v in s and s[v] != c for (v, s, c) in self.q)
        z2 = any(x[0] == y[0] and x[2] != y[2] and (x[1] == y[1] or self.ktop(x[0], x[1], y[1]))
                 for x in self.qvars for y in self.qvars)
        self.zero = z1 or z2
        return self.zero or not self.bads


class Countermodels:
    def __init__(self, ch, bad):
        self.ch = ch
        self.bad = bad
        self.G = ch.G

    def name(self, W, s):
        ch = self.ch
        labs = sorted(set(c for (_, _, c) in ch.qvars if ch.cst(ch.top, W, s, c)))
        assert len(labs) <= 1, 'two labels in one class without zeroQ'
        if labs:
            return ('L', labs[0])
        reps = [k for k in ch.vars if k[0] == W and ch.ktop(W, s, k[1])]
        return ('V', reps[0]) if reps else None

    def slot_name(self, t, P):
        td = dict(t)
        if P in td:
            return ('L', td[P])
        return self.name(P, minimize(self.G, t, P))

    def tup(self, W, t):
        return tuple(self.slot_name(t, P) for P in self.G.obs_pa(W))

    def build(self):
        ch, G = self.ch, self.G
        self.T = {}
        for (W, t) in ch.vars:
            nm = self.name(W, t)
            assert nm is not None
            tp = self.tup(W, t)
            assert None not in tp
            old = self.T.setdefault(W, {}).setdefault(tp, nm)
            assert old == nm, 'equal parent names, different names'
        kind, k, k2, P = self.bad
        if kind == 'D1':
            assert self.slot_name(k[1], P) != self.slot_name(k2[1], P)
        else:
            assert self.slot_name(k[1], k2[0]) != self.name(k2[0], k2[1])
        W0, W1 = k[0], k2[0]
        if W0 == W1:
            self.chain = [(W0, self.tup(*k)), (W0, self.tup(*k2))]
            assert self.chain[0][1] != self.chain[1][1]
            self.src = ['own']
        else:
            adj = {w: [] for w in ch.verts}
            for a in ch.verts:
                for b in ch.verts:
                    if a != b:
                        for u in G.U:
                            if u in G.pa[a] and u in G.pa[b]:
                                adj[a].append((b, u))
            prev = {W0: None}
            dq = deque([W0])
            while dq:
                a = dq.popleft()
                for b, u in adj[a]:
                    if b not in prev:
                        prev[b] = (a, u)
                        dq.append(b)
            assert W1 in prev
            path, srcs, w = [W1], [], W1
            while prev[w] is not None:
                a, u = prev[w]
                path.append(a)
                srcs.append(u)
                w = a
            path.reverse()
            srcs.reverse()
            ks = {}
            for (W, t) in ch.vars:
                ks.setdefault(W, (W, t))
            self.chain = [(W0, self.tup(*k))] + [(w, self.tup(*ks[w])) for w in path[1:-1]] + \
                [(W1, self.tup(*k2))]
            self.src = srcs
            assert len(set(w for w, _ in self.chain)) == len(self.chain)
        self.m = len(self.chain) - 1
        self.idx = {el: i for i, el in enumerate(self.chain)}
        self.labels = {}
        for (v, s, c) in ch.q:
            self.labels.setdefault(v, set()).add(c)
            for u, d in s.items():
                self.labels.setdefault(u, set()).add(d)

    def bit(self, i, y, c):
        s = 0
        if i > 0:
            s ^= y[i - 1]
        if i < self.m:
            s ^= y[i]
        if i == self.m:
            s ^= c
        return s

    def resp(self, W, vals, y, c):
        tp = tuple(vals[P] for P in self.G.obs_pa(W))
        nm = self.T.get(W, {}).get(tp)
        if nm is None:
            return None
        i = self.idx.get((W, tp))
        if i is not None and self.bit(i, y, c) == 0:
            return None
        return nm

    def world(self, x, y, c):
        vals = {}
        for W in range(self.G.n):
            vals[W] = x[W] if W in x else self.resp(W, vals, y, c)
        return vals

    def holds(self, y, c):
        for (v, s, c0) in self.ch.q:
            w = self.world({u: ('L', d) for u, d in s.items()}, y, c)
            if w[v] != ('L', c0):
                return False
        return True

    def domain(self, W):
        d = {None, ('L', 99)}
        d |= set(self.T.get(W, {}).values())
        d |= {('L', c) for c in self.labels.get(W, ())}
        for V2 in range(self.G.n):
            pa = self.G.obs_pa(V2)
            if W in pa:
                j = pa.index(W)
                d |= {tp[j] for tp in self.T.get(V2, {})}
        return sorted(d, key=repr)


def random_query(rng, G):
    q = []
    for _ in range(rng.randint(1, 3)):
        v = rng.randrange(G.n)
        others = [u for u in range(G.n) if u != v]
        X = rng.sample(others, min(rng.choice([0, 1, 1, 2]), len(others)))
        q.append((v, {u: rng.randint(0, 2) for u in X}, rng.randint(0, 2)))
    if rng.random() < 0.15 and q:
        v, s, c = q[0]
        if s:
            u = next(iter(s))
            q.append((v, {u: rng.randint(0, 2)}, c))
    return q


def check_models(G, ch, cm):
    ys = list(itertools.product([0, 1], repeat=cm.m))
    # 2. all-success evaluation
    good = [c for c in (0, 1) if any(all(cm.bit(i, y, c) for i in range(cm.m + 1)) for y in ys)]
    assert len(good) == 1
    cg = good[0]
    ystar = next(y for y in ys if all(cm.bit(i, y, cg) for i in range(cm.m + 1)))
    for (W, t) in ch.vars:
        w = cm.world({u: ('L', d) for u, d in dict(t).items()}, ystar, cg)
        assert w[W] == cm.name(W, t), 'all-success evaluation'
    assert cm.holds(ystar, cg)
    # 4. the query
    p = [sum(cm.holds(y, c) for y in ys) for c in (0, 1)]
    assert p[cg] == 1 and p[1 - cg] == 0, ('query', p)
    # 3. P*: every intervention on observed vertices, every value
    doms = [cm.domain(W) for W in range(G.n)]
    for r in range(G.n + 1):
        for X in itertools.combinations(range(G.n), r):
            for xv in itertools.product(*[doms[W] for W in X]):
                x = dict(zip(X, xv))
                laws = [Counter(tuple(sorted(cm.world(x, y, c).items(), key=repr)) for y in ys)
                        for c in (0, 1)]
                assert laws[0] == laws[1], ('P* differs', G.pa, ch.q, x)


def main():
    iters = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 7)
    global PBI
    PBI = float(sys.argv[3]) if len(sys.argv) > 3 else 0.35
    tested, kinds, lengths, own = 0, Counter(), Counter(), 0
    for _ in range(iters * 50):
        if tested >= iters:
            break
        G = random_graph(rng, rng.randint(2, 5))
        q = random_query(rng, G)
        ch = Check(G, q)
        if ch.run():
            continue
        tested += 1
        for bad in ch.bads:
            cm = Countermodels(ch, bad)
            cm.build()
            kinds[bad[0]] += 1
            lengths[cm.m] += 1
            own += cm.src == ['own']
            check_models(G, ch, cm)
    print('queries', tested, 'density', PBI, 'witnesses', dict(kinds), 'chain lengths', dict(sorted(lengths.items())),
          'own-randomness chains', own)
    print('OK')


if __name__ == '__main__':
    main()
