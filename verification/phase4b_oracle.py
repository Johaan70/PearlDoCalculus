r"""Phase 4b, unit B1, check D12 (docs/design-phase4b.md, section 3.6): an exact oracle for the
identifiability of conditional counterfactuals P(gamma | delta), reading (V), on a corpus.

Usage: python3 -I verification/phase4b_oracle.py verification [part]      (about 10 minutes)
  part: 'all' (default), 'd9' (D9's queries only) or 'small' (the three-vertex corpus only).
  The recorded output is phase4b_oracle_output.txt.

Every query gets a verdict from `decide`, the procedure of section 3.5 (the amended IDC*,
`idcStarA`, with line 4 as T1), and a certificate:

YES certificates (soundness proved in Lean or proposed in the note):
  vacuous   zeroQ(delta): P(delta) = 0 in every model (S1; SP08: UNDEFINED);
  zero      zeroQ(gamma and delta) at some step: the value is 0 (S1);
  one       every event of gamma dropped by S2: the value is 1;
  line5     line 5's check passes on delta' and on gamma' and delta' (idcStar_sound's
            line 5, after the steps S2 and S4).
  Every YES is compared with the direct conditional in random binary models, exactly:
  the value through the final pair (by phase4_checks.ctfid, from P* of the model) must be
  the model's P(gamma | delta).

NO certificates:
  L1        the check passes on delta' and fails on gamma' and delta' (lemma L1, from the
            check's completeness, Ctf.ctfCheck_iff);
  L2        the check passes on gamma' and delta' and fails on delta' (lemma L2);
  witness   an explicit pair of models, checked here in exact arithmetic on the original
            query (gamma, delta): the same P* (the law of every observed vertex under every
            intervention on observed vertices, at every value), a positive observed law in
            both, delta possible in both, and different conditionals.
  A residual NO (the check fails on both parts) needs a witness. A residual NO without one
  is OPEN, and a stop for the owner (the note's stop rule). L1 and L2 queries are also
  searched for witnesses, as a check of the two lemmas; failing to find one there is
  recorded, not a stop.

The witness generators (section 3.6):
  W1  couplings: a random model with value sets one larger than the labels at each vertex
      (at least two values), and the same model with the response functions of each vertex
      coupled independently or comonotonically (the one-argument marginals, so the
      kernels, are unchanged); noise epsilon on top of each (lemma N).
  W1+ the same with value sets two larger than the labels (at least three values). Added
      after the first run, which left 27 residual queries of the small corpus open: there
      delta forces a vertex to differ from its only label (V1 = 0 and V1_{v0=0} = 1 force
      V0 != 0), so a witness needs a value that is neither the label nor the one other
      value, as in D11's query (0, 3).
  W3  chain families: the two models of the check's completeness construction (M7b/M8,
      phase4_complete.Countermodels) for a failed Definition 6 pair of gamma' and delta'
      or of delta', with the bit c drawn with probability p, and noise epsilon.
  W4  latent swaps (added after the first run; see w4_models): a uniform latent bit U on
      the bidirected edge between v and its parent w; v's response at one argument x reads
      U, and w's response permutes its values other than x_w when U = 1. The second model
      swaps v's two laws at x. P* is kept, since every term of P* in which v reads x has
      w = x_w or w intervened on; a counterfactual that reads v at x while w differs from
      x_w can change. It covers the residual queries whose delta forces a vertex away
      from a value through a cross-world event, which couplings at one vertex (W1) cannot
      reach and on which the chain models (W3) are degenerate (gamma does not read the
      chain).
  W2 (linear witnesses) is not implemented: W1, W3 and W4 are tried first, and W2 is needed
  only if they leave a query open (see the output).

The corpus:
  d9     D9's 1 209 queries (verification/phase4_idc_reference.py, seed 20261204);
  small  every query on every ADMG with three observed vertices: two or three events in
         all, gamma and delta nonempty, at most two subscript vertices per event, labels
         in {0, 1}; minimized, and taken up to renaming vertices and swapping the two labels
         at a vertex.

Also reported: the order dependence of S2 and S4 (four random orders per query), and the
counts per candidate line-4 test of section 4: T0 (the frozen test, no S2), T1 (with S2,
the procedure), T2 and T2' (the merged graph, with and without the conditioning set), T3
(several events moved at once: does a set pass where no single event does?).
"""
import itertools
import os
import random
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction as F

sys.path.insert(0, os.path.abspath(sys.argv[1]))
import phase4_checks as P  # noqa: E402
import phase4_idc_reference as R  # noqa: E402
import phase4_complete as C  # noqa: E402

SEED = 20261208

# ------------------------------------------------------------------ the procedure


class Decider:
    """The decision procedure on one graph (P.ADMG: observed 0..n-1, parents below,
    one latent per bidirected edge). Queries are lists of events (v, subscript, label),
    the subscript a sorted tuple of (vertex, label)."""

    def __init__(self, G):
        self.G = G
        self.CG = C.Graph(G.n, [list(p) for p in G.pa], list(G.bi))
        self.memo = {}

    def check(self, q):
        """The port of Ctf.ctfCheck: 'zero' (zeroQ), 'ok' or 'fail'."""
        k = frozenset(q)
        if k not in self.memo:
            ch = C.Check(self.CG, [(v, dict(s), x) for (v, s, x) in sorted(k)])
            ok = ch.run()
            self.memo[k] = 'zero' if ch.zero else 'ok' if ok else 'fail'
        return self.memo[k]

    def implied(self, rest, e):
        """S2: the check of `rest` gives e's variable the constant e's label (cstW)."""
        v, s, x = e
        ch = C.Check(self.CG, [(u, dict(t), y) for (u, t, y) in rest])
        return ch.cst(ch.top, v, C.minimize(self.CG, C.fz(dict(s)), v), x)

    def drop_implied(self, g, d, rng=None):
        g = list(g)
        changed = True
        while changed:
            changed = False
            order = list(g)
            if rng is not None:
                rng.shuffle(order)
            for e in order:
                rest = [x for x in g if x != e] + list(d)
                if self.implied(rest, e):
                    g.remove(e)
                    changed = True
                    break
        return g

    # line 4 ----------------------------------------------------------------

    def twin_move(self, g, d, rng=None):
        """The frozen test4/step4 (the twin graph of unmerged copies, conditioned on the
        other copies of delta, edges out of the moved copy removed), as in D9 and D11."""
        G = self.G
        nodes, par, alln, edges = R.copy_graph(G, g + d)
        gcls = set((v, s) for (v, s, _) in g)
        dl = list(d)
        if rng is not None:
            rng.shuffle(dl)
        for (v, s, x) in dl:
            c = (v, s)
            if c in gcls:
                continue
            e2 = [(a, b) for (a, b) in edges if a != c]
            Cs = set((u, t) for (u, t, _) in d) - {c}
            if P.dsep(alln, e2, {c}, gcls, Cs):
                de = R.desc(nodes, par, c)
                ng = [(u, P.S({**dict(t), v: x}) if (u, t) in de else t, y) for (u, t, y) in g]
                nd = [(u, P.S({**dict(t), v: x}) if (u, t) in de else t, y)
                      for (u, t, y) in d if (u, t) != c]
                return ng, nd
        return None

    def merged_move(self, g, d, cond, rng=None):
        """Line 4 on the merged counterfactual graph (reading m), with (T2) or without (T2')
        the conditioning set; the move as in phase4_checks.idcstar."""
        G = self.G
        cg = P.make_cg(G, g + d)
        if cg is None:
            return 'ZERO'
        gcls = set(cg.find((v, s)) for (v, s, _) in g)
        nodes, edges = P.cg_dag(G, cg)
        dl = list(d)
        if rng is not None:
            rng.shuffle(dl)
        for (v, s, x) in dl:
            c = cg.find((v, s))
            if c in gcls:
                continue
            e2 = [(a, b) for (a, b) in edges if a != c]
            Cs = (set(cg.find((u, t)) for (u, t, _) in d) - {c}) if cond else set()
            if P.dsep(nodes, e2, {c}, gcls, Cs):
                de = P.descendants(cg, c)
                ng = [(u, P.S({**dict(t), v: x}) if cg.find((u, t)) in de else t, y)
                      for (u, t, y) in g]
                nd = [(u, P.S({**dict(t), v: x}) if cg.find((u, t)) in de else t, y)
                      for (u, t, y) in d if cg.find((u, t)) != c]
                return ng, nd
        return None

    def set_passes(self, g, d):
        """T3: a set S of two or more events of delta, no copy of gamma, such that gamma is
        d-separated from S given the rest of delta on the twin graph without the edges out
        of S."""
        nodes, par, alln, edges = R.copy_graph(self.G, g + d)
        gcls = set((v, s) for (v, s, _) in g)
        cands = sorted(set((v, s) for (v, s, _) in d) - gcls)
        allc = set((u, t) for (u, t, _) in d)
        for k in range(2, len(cands) + 1):
            for Sset in itertools.combinations(cands, k):
                Sset = set(Sset)
                e2 = [(a, b) for (a, b) in edges if a not in Sset]
                if P.dsep(alln, e2, Sset, gcls, allc - Sset):
                    return True
        return False

    # the procedure ---------------------------------------------------------------

    def decide(self, gamma, delta, test='T1', rng=None):
        """Returns (verdict, how, (gamma', delta'), number of line-4 moves).
        verdict 'YES' or 'NO'; how: vacuous, zero, one, line5, L1, L2, residual."""
        G = self.G
        d = R.norm(G, delta)
        if d is None:
            return 'YES', 'vacuous', None, 0
        d = sorted(set(d))
        g = R.norm(G, gamma)
        if self.check(d) == 'zero':
            return 'YES', 'vacuous', None, 0
        if g is None:
            return 'YES', 'zero', None, 0
        g = sorted(set(g))
        moves = 0
        while True:
            if self.check(g + d) == 'zero':
                return 'YES', 'zero', (g, d), moves
            if test != 'T0':
                g = self.drop_implied(g, d, rng)
            if not g:
                return 'YES', 'one', (g, d), moves
            if test in ('T0', 'T1'):
                mv = self.twin_move(g, d, rng)
            else:
                mv = self.merged_move(g, d, test == 'T2', rng)
                if mv == 'ZERO':
                    return 'YES', 'zero', (g, d), moves
            if mv is None:
                break
            moves += 1
            ng, nd = R.norm(G, mv[0]), R.norm(G, mv[1])
            assert nd is not None, 'a move made delta contradictory'
            if ng is None:
                return 'YES', 'zero', (g, d), moves
            g, d = sorted(set(ng)), sorted(set(nd))
        cd, cj = self.check(d), self.check(g + d)
        assert 'zero' not in (cd, cj)
        if cd == 'ok':
            return ('YES', 'line5', (g, d), moves) if cj == 'ok' else ('NO', 'L1', (g, d), moves)
        if cj == 'ok':
            return 'NO', 'L2', (g, d), moves
        return 'NO', 'residual', (g, d), moves


# ------------------------------------------------------------------ models with any value sets


class Law:
    """The law of one observed vertex's response function, given the values of its
    incident latents. kind 'table': a finite list of (p, fn), fn(pa values, latent values)
    -> value; 'indep' / 'quant': the one-argument marginals of a base law, coupled
    independently or comonotonically (values ordered as in dom). eps: with probability
    eps the vertex uses a uniformly random function instead (lemma N's noise)."""

    def __init__(self, kind, dom, outcomes=None, base=None, eps=F(0)):
        self.kind, self.dom, self.out, self.base, self.eps = kind, dom, outcomes, base, eps
        self.cache = {}

    def noisy(self, eps):
        return Law(self.kind, self.dom, self.out, self.base, eps)

    def _joint0(self, u, args, vals):
        if self.kind == 'table':
            return sum((p for p, fn in self.out
                        if all(fn(a, u) == x for a, x in zip(args, vals))), F(0))
        if self.kind == 'indep':
            pr = F(1)
            for a, x in zip(args, vals):
                pr *= self.base.kernel(u, a, x)
            return pr
        # comonotone: the value at argument a is the quantile of one uniform variable
        lo, hi = F(0), F(1)
        for a, x in zip(args, vals):
            i = self.dom.index(x)
            below = sum((self.base.kernel(u, a, y) for y in self.dom[:i]), F(0))
            lo = max(lo, below)
            hi = min(hi, below + self.base.kernel(u, a, x))
        return max(F(0), hi - lo)

    def joint(self, u, args, vals):
        """P(R(a_i) = x_i for all i | latents u), for distinct arguments a_i."""
        key = (u, tuple(args), tuple(vals))
        if key not in self.cache:
            pr = self._joint0(u, args, vals)
            if self.eps:
                pr = (1 - self.eps) * pr + self.eps * F(1, len(self.dom) ** len(args))
            self.cache[key] = pr
        return self.cache[key]

    def kernel(self, u, a, x):
        return self.joint(u, (a,), (x,))


class Model:
    """A model on the latent DAG of G (one latent per bidirected edge, independent, with
    finite laws `lat`), with value sets `dom` and response-function laws `laws`.
    iota(v, label) is the value of a label at v."""

    def __init__(self, G, dom, lat, laws, iota):
        self.G, self.dom, self.lat, self.laws, self.iota = G, dom, lat, laws, iota
        self.inc = [G.inc(v) for v in range(G.n)]

    def configs(self):
        for us in itertools.product(*self.lat):
            pu = F(1)
            for p, _ in us:
                pu *= p
            yield tuple(x for _, x in us), pu

    def prob(self, events):
        """P(the conjunction of the events), events with labels."""
        G = self.G
        evs = [(v, tuple(sorted((u, self.iota(u, y)) for u, y in s)), self.iota(v, x))
               for (v, s, x) in events]
        worlds = sorted(set(s for (_, s, _) in evs))
        wdict = [dict(w) for w in worlds]
        need = set(v for (v, _, _) in evs)
        stack = list(need)
        while stack:
            w = stack.pop()
            for p in G.pa[w]:
                if p not in need:
                    need.add(p)
                    stack.append(p)
        byv = defaultdict(list)
        for (v, s, x) in evs:
            byv[v].append((worlds.index(s), x))
        total = F(0)
        for u, pu in self.configs():
            states = {(): pu}
            order = sorted(need)
            for v in order:
                law = self.laws[v]
                ui = tuple(u[i] for i in self.inc[v])
                new = defaultdict(F)
                pos = {q: order.index(q) for q in G.pa[v]}
                for st, p in states.items():
                    args = []
                    for wi, wd in enumerate(wdict):
                        if v in wd:
                            args.append(None)
                        else:
                            args.append(tuple(st[pos[q]][wi] for q in G.pa[v]))
                    dist = sorted(set(a for a in args if a is not None), key=repr)
                    for vals in itertools.product(self.dom[v], repeat=len(dist)):
                        pr = law.joint(ui, dist, vals) if dist else F(1)
                        if pr == 0:
                            continue
                        amap = dict(zip(dist, vals))
                        row = tuple(wdict[wi][v] if args[wi] is None else amap[args[wi]]
                                    for wi in range(len(worlds)))
                        if any(row[wi] != x for wi, x in byv.get(v, ())):
                            continue
                        new[st + (row,)] += p * pr
                states = new
            total += sum(states.values(), F(0))
        return total

    def interventional(self):
        """{(X, assignment of all observed vertices): P_x(the others)} for every set X of
        observed vertices: P*, with X's values read from the assignment."""
        G = self.G
        out = defaultdict(F)
        assigns = list(itertools.product(*self.dom))
        for u, pu in self.configs():
            for a in assigns:
                ks = []
                for v in range(G.n):
                    ui = tuple(u[i] for i in self.inc[v])
                    pa = tuple(a[q] for q in G.pa[v])
                    ks.append(self.laws[v].kernel(ui, pa, a[v]))
                for X in range(1 << G.n):
                    pr = pu
                    for v in range(G.n):
                        if not X >> v & 1:
                            pr *= ks[v]
                            if pr == 0:
                                break
                    out[(X, a)] += pr
        return out


def verify_pair(M1, M2, gamma, delta):
    """The certificate check: the same P*, positive observed laws, delta possible in both,
    different conditionals. Returns (ok, reason, c1, c2)."""
    p1, p2 = M1.prob(delta), M2.prob(delta)
    if p1 == 0 or p2 == 0:
        return False, 'delta impossible', None, None
    c1, c2 = M1.prob(gamma + delta) / p1, M2.prob(gamma + delta) / p2
    if c1 == c2:
        return False, 'same conditional', c1, c2
    if M1.dom != M2.dom:
        return False, 'value sets differ', c1, c2
    I1, I2 = M1.interventional(), M2.interventional()
    if I1 != I2:
        return False, 'P* differs', c1, c2
    if any(I1[(0, a)] == 0 for a in itertools.product(*M1.dom)):
        return False, 'observed law not positive', c1, c2
    return True, 'ok', c1, c2


def labels_at(G, events):
    lab = defaultdict(set)
    for (v, s, x) in events:
        lab[v].add(x)
        for u, y in s:
            lab[u].add(y)
    return lab


def rand_law(rng, k):
    w = [rng.randint(1, 4) for _ in range(k)]
    return [F(x, sum(w)) for x in w]


def w1_models(G, gamma, delta, rng, eps, extra=1):
    """W1: a random model and its two recouplings, with noise eps; value sets `extra`
    larger than the labels at each vertex, at least 1 + extra."""
    lab = labels_at(G, gamma + delta)
    dom = [tuple(range(max(1 + extra, len(lab[v]) + extra))) for v in range(G.n)]
    lat = [[(p, i) for i, p in enumerate(rand_law(rng, 2))] for _ in G.bi]
    base = []
    for v in range(G.n):
        args = list(itertools.product(*[dom[q] for q in G.pa[v]]))
        us = list(itertools.product(*[range(2) for _ in G.inc(v)]))
        outs = []
        for p in rand_law(rng, 3):
            tab = {(a, u): rng.choice(dom[v]) for a in args for u in us}
            outs.append((p, lambda a, u, tab=tab: tab[(a, u)]))
        base.append(Law('table', dom[v], outs))
    iota = lambda v, x: x  # noqa: E731
    out = {}
    for kind in ('orig', 'indep', 'quant'):
        laws = [b if kind == 'orig' else Law(kind, dom[v], base=b) for v, b in enumerate(base)]
        out[kind] = Model(G, dom, lat, [lw.noisy(eps) for lw in laws], iota)
    return out


def w3_models(D, gamma, delta, q, eps, ps):
    """W3: for every failed Definition 6 pair of the check of q, the chain models with the
    bit c drawn with probability p (for p in ps), and noise eps. Yields (bad, {p: model})."""
    G = D.G
    ch = C.Check(D.CG, [(v, dict(s), x) for (v, s, x) in q])
    if ch.run():
        return
    lab = labels_at(G, gamma + delta)
    for bad in ch.bads:
        cm = C.Countermodels(ch, bad)
        try:
            cm.build()
        except AssertionError:
            continue
        dom = []
        for W in range(G.n):
            d0 = set(cm.domain(W)) | {('L', c) for c in lab[W]}
            dom.append(tuple(sorted(d0, key=repr)))
        # the edge bits: on the shared latents, or the vertex's own randomness
        lat_bits = {s - G.n: j for j, s in enumerate(cm.src) if s != 'own'}
        own = cm.src == ['own']
        lat = [[(F(1, 2), 0), (F(1, 2), 1)] if i in lat_bits else [(F(1), 0)]
               for i in range(len(G.bi))]
        models = {}
        for p in ps:
            laws = []
            for W in range(G.n):
                inc = G.inc(W)
                cpos = {cm.idx[el] for el in cm.chain if el[0] == W}
                last = cm.m in cpos
                noise = [((y0, c), F(1)) for y0 in (0, 1) for c in (0, 1)] if own else \
                    [((0, c), F(1)) for c in (0, 1)]
                outs = []
                for (y0, c), _ in noise:
                    pr = (F(1, 2) if own else F(1)) * \
                        ((p if c else 1 - p) if last else (F(1, 2)))
                    if pr == 0:
                        continue

                    def fn(a, u, W=W, y0=y0, c=c, inc=inc):
                        nm = cm.T.get(W, {}).get(a)
                        if nm is None:
                            return None
                        i = cm.idx.get((W, a))
                        if i is None:
                            return nm
                        y = [0] * cm.m
                        for j in range(cm.m):
                            if own:
                                y[j] = y0
                            else:
                                li = cm.src[j] - G.n
                                if li in inc:
                                    y[j] = u[inc.index(li)]
                        b = 0
                        if i > 0:
                            b ^= y[i - 1]
                        if i < cm.m:
                            b ^= y[i]
                        if i == cm.m:
                            b ^= c
                        return nm if b else None
                    outs.append((pr, fn))
                laws.append(Law('table', dom[W], outs).noisy(eps))
            models[p] = Model(G, dom, lat, laws, lambda v, x: ('L', x))
        yield bad, models


def w4_models(G, gamma, delta, rng, eps, i, v, x):
    """W4, a latent swap: the latent U of bidirected edge i is a uniform bit, and v is one
    of its two vertices, w the other, a parent of v. No law reads U except two: v's
    response at its argument x (one law for U = 0, another for U = 1), and w's response,
    where U = 1 permutes the values other than x's value of w, so that P(w = x_w | rest)
    does not read U. The second model swaps v's two laws at x. In every term of P* where
    v reads the argument x, w is x_w or intervened on, so U's two values enter it
    symmetrically, and the swap keeps P*. A counterfactual can read v at x while w is
    not x_w; there the swap can change the value."""
    lab = labels_at(G, gamma + delta)
    dom = [tuple(range(max(3, len(lab[z]) + 2))) for z in range(G.n)]
    w = [z for z in G.bi[i] if z != v][0]
    xw = x[G.pa[v].index(w)]
    others = [y for y in dom[w] if y != xw]
    perm = dict(zip(others, others[1:] + others[:1]))
    lat = [[(F(1, 2), 0), (F(1, 2), 1)] if j == i else
           [(p, k) for k, p in enumerate(rand_law(rng, 2))] for j in range(len(G.bi))]
    models = []
    tabs = {}
    for z in range(G.n):
        inc = G.inc(z)
        args = list(itertools.product(*[dom[q] for q in G.pa[z]]))
        us = list(itertools.product(*[range(2) for _ in inc]))
        tabs[z] = [(p, {(a, u): rng.choice(dom[z]) for a in args for u in us},
                    {(u,): rng.choice(dom[z]) for u in us})
                   for p in rand_law(rng, 3)]
    for swap in (False, True):
        laws = []
        for z in range(G.n):
            inc = G.inc(z)
            k = inc.index(i) if i in inc else None
            outs = []
            for p, tab, tabx in tabs[z]:
                def fn(a, u, z=z, tab=tab, tabx=tabx, k=k, swap=swap):
                    uu = tuple(0 if j == k else u[j] for j in range(len(u)))
                    if z == v and a == x:
                        ue = u[k] ^ (1 if swap else 0)
                        return tabx[(uu,)] if ue else tab[(a, uu)]
                    y = tab[(a, uu)]
                    if z == w and u[k] == 1 and y != xw:
                        return perm[y]
                    return y
                outs.append((p, fn))
            laws.append(Law('table', dom[z], outs).noisy(eps))
        models.append(Model(G, dom, lat, laws, lambda z, y: y))
    return models


def find_witness(D, gamma, delta, pair, rng, budget=4):
    """Try W1, W1+, W3, then W4 and a longer W1+. Returns a description of a verified
    witness, or None."""
    G = D.G
    for extra in (1, 2):
        for eps in (F(1, 10), F(1, 1000)):
            for _ in range(budget):
                ms = w1_models(G, gamma, delta, rng, eps, extra)
                for a, b in (('orig', 'indep'), ('orig', 'quant'), ('indep', 'quant')):
                    ok, why, c1, c2 = verify_pair(ms[a], ms[b], gamma, delta)
                    if ok:
                        return ('W1' if extra == 1 else 'W1+', a, b, str(eps), str(c1),
                                str(c2))
    if pair is None:
        return None
    g, d = pair
    for q in (g + d, d):
        for eps in (F(1, 10), F(1, 1000)):
            for bad, ms in w3_models(D, gamma, delta, q, eps, (F(0), F(1, 2), F(1))):
                for a, b in ((F(0), F(1)), (F(0), F(1, 2)), (F(1, 2), F(1))):
                    ok, why, c1, c2 = verify_pair(ms[a], ms[b], gamma, delta)
                    if ok:
                        return ('W3', 'joint' if q is not d else 'delta', bad[0], str(eps),
                                f'p={a},{b}', str(c1), str(c2))
    for eps in (F(1, 10), F(1, 1000)):
        for i, e in enumerate(G.bi):
            for v in e:
                w = [z for z in e if z != v][0]
                if w not in G.pa[v]:
                    continue
                lab = labels_at(G, gamma + delta)
                dom = [tuple(range(max(3, len(lab[z]) + 2))) for z in range(G.n)]
                for x in itertools.product(*[dom[q] for q in G.pa[v]]):
                    for _ in range(budget):
                        m1, m2 = w4_models(G, gamma, delta, rng, eps, i, v, x)
                        ok, why, c1, c2 = verify_pair(m1, m2, gamma, delta)
                        if ok:
                            return ('W4', f'edge {e}, vertex {v}, argument {x}', str(eps),
                                    str(c1), str(c2))
    for eps in (F(1, 10), F(1, 1000)):
        for _ in range(8 * budget):
            ms = w1_models(G, gamma, delta, rng, eps, 2)
            for a, b in (('orig', 'indep'), ('orig', 'quant'), ('indep', 'quant')):
                ok, why, c1, c2 = verify_pair(ms[a], ms[b], gamma, delta)
                if ok:
                    return ('W1+', a, b, str(eps), str(c1), str(c2))
    return None


# ------------------------------------------------------------------ values of YES


def yes_value(D, how, pair, M):
    """The value that the certificate gives in the binary model M (None for vacuous)."""
    if how == 'vacuous':
        return None
    if how == 'zero':
        return F(0)
    if how == 'one':
        return F(1)
    g, d = pair
    return P.ctfid(D.G, g + d, M) / P.ctfid(D.G, d, M)


def check_yes(D, gamma, delta, how, pair, M):
    pd = M.prob(delta)
    if how == 'vacuous':
        return pd == 0
    if pd == 0:
        return None  # the conditional is undefined in M
    return yes_value(D, how, pair, M) == M.prob(gamma + delta) / pd


# ------------------------------------------------------------------ the corpora


def small_corpus():
    """Every query on every ADMG with three observed vertices, up to symmetry."""
    out = {}
    trips = [(0, 1), (0, 2), (1, 2)]
    for dmask in range(8):
        for bmask in range(8):
            pa = [[], [], []]
            for i, (a, b) in enumerate(trips):
                if dmask >> i & 1:
                    pa[b].append(a)
            bi = [trips[i] for i in range(3) if bmask >> i & 1]
            G = P.ADMG(3, pa, bi)
            evs = set()
            for v in range(3):
                others = [u for u in range(3) if u != v]
                for k in range(3):
                    for X in itertools.combinations(others, k):
                        for xs in itertools.product((0, 1), repeat=k):
                            for x in (0, 1):
                                evs.add((v, P.minimize(G, v, tuple(zip(X, xs))), x))
            evs = sorted(evs)
            for ng in (1, 2):
                for nd in range(1, 4 - ng):
                    for g in itertools.combinations(evs, ng):
                        for d in itertools.combinations(evs, nd):
                            key = canon(G, g, d)
                            if key not in out:
                                out[key] = (G, list(g), list(d))
    return list(out.values())


def canon(G, g, d):
    best = None
    for perm in itertools.permutations(range(G.n)):
        edges = sorted((perm[p], perm[v]) for v in range(G.n) for p in G.pa[v])
        if any(a > b for a, b in edges):
            continue
        bi = sorted(tuple(sorted((perm[a], perm[b]))) for a, b in G.bi)
        for flips in itertools.product((0, 1), repeat=G.n):
            def tr(e):
                v, s, x = e
                return (perm[v], tuple(sorted((perm[u], y ^ flips[u]) for u, y in s)),
                        x ^ flips[v])
            key = (tuple(edges), tuple(bi), tuple(sorted(set(map(tr, g)))),
                   tuple(sorted(set(map(tr, d)))))
            if best is None or key < best:
                best = key
    return best


# ------------------------------------------------------------------ the run


def run_corpus(name, rows, wrng, st, ex, opened, slow_witness=True):
    t0 = time.time()
    deciders = {}
    for k in ('order-dependent', 'T3 gain', 'YES value WRONG', 'NO residual OPEN'):
        st[f'{name} {k}'] += 0
    for r in rows:
        G, g, d = r['G'], r['g'], r['d']
        key = (tuple(G.pa), tuple(G.bi))
        D = deciders.setdefault(key, Decider(G))
        verdict, how, pair, moves = D.decide(g, d)
        st[f'{name} {verdict} {how}'] += 1
        # the order test: four random orders of S2 and S4
        for k in range(4):
            v2, h2, p2, _ = D.decide(g, d, 'T1', random.Random(SEED + 17 * k + len(g)))
            if (v2, h2) != (verdict, how):
                st[f'{name} order-dependent'] += 1
                ex['order'].append((name, G.pa, G.bi, g, d, (verdict, how), (v2, h2)))
                break
        # the other line-4 tests
        for t in ('T0', 'T2', "T2'"):
            vt, ht, _, _ = D.decide(g, d, t)
            st[f'{name} {t} {vt}'] += 1
            if vt == 'YES' and verdict == 'NO':
                st[f'{name} {t} YES where T1 says NO ({how})'] += 1
                ex[f'{t}>T1'].append((name, G.pa, G.bi, g, d, how))
                if t == 'T2':
                    # D9's own implementation of reading m (phase4_checks.idcstar, with the
                    # conditioning set) against the direct conditional in random models
                    mrng = random.Random(SEED + 3)
                    bad = 0
                    for _ in range(20):
                        M = P.SCM(G, mrng)
                        if M.prob(d) == 0:
                            continue
                        val = R.run(P.idcstar, G, g, d, M, True, True)
                        bad += val != 'FAIL' and val != M.prob(g + d) / M.prob(d)
                    st[f'{name} T2 YES where T1 says NO: D9 reading m wrong in some model'] \
                        += bad > 0
            if vt == 'NO' and verdict == 'YES':
                st[f'{name} {t} NO where T1 says YES'] += 1
        if how in ('L1', 'L2', 'residual') and D.set_passes(*pair):
            st[f'{name} T3 gain'] += 1
            ex['T3'].append((name, G.pa, G.bi, g, d))
        # YES: exact values in random binary models
        if verdict == 'YES':
            for M in r['models']:
                res = check_yes(D, g, d, how, pair, M)
                st[f'{name} YES value ' + {True: 'right', False: 'WRONG',
                                           None: 'undefined'}[res]] += 1
                if res is False:
                    ex['wrong'].append((name, G.pa, G.bi, g, d, how, pair))
            continue
        # NO: a witness
        if how == 'residual' or slow_witness:
            w = find_witness(D, g, d, pair, wrng)
            if w:
                st[f'{name} NO {how} witnessed {w[0]}'] += 1
                if len(ex[f'w {how} {w[0]}']) < 3:
                    ex[f'w {how} {w[0]}'].append((name, G.pa, G.bi, g, d, pair, w))
            elif how == 'residual':
                st[f'{name} NO residual OPEN'] += 1
                opened.append((name, r.get('id'), G.pa, G.bi, g, d, pair))
            else:
                st[f'{name} NO {how} no explicit witness'] += 1
                if len(ex[f'nowit {how}']) < 3:
                    ex[f'nowit {how}'].append((name, G.pa, G.bi, g, d, pair))
    st[f'{name} seconds'] = int(time.time() - t0)


def d9_rows():
    rows = []
    for r in R.queries():
        rows.append(dict(G=r['G'], g=r['g'], d=r['d'], models=[r['M']], id=(r['i'], r['j'])))
    return rows


def small_rows(rng):
    rows = []
    models = {}
    for (G, g, d) in small_corpus():
        key = (tuple(G.pa), tuple(G.bi))
        if key not in models:
            models[key] = [P.SCM(G, rng) for _ in range(2)]
        rows.append(dict(G=G, g=g, d=d, models=models[key]))
    return rows


def main():
    part = sys.argv[2] if len(sys.argv) > 2 else 'all'
    st, ex, opened = Counter(), defaultdict(list), []
    wrng = random.Random(SEED + 1)
    if part in ('all', 'd9'):
        rows = d9_rows()
        st['d9 queries'] = len(rows)
        run_corpus('d9', rows, wrng, st, ex, opened)
    if part in ('all', 'small'):
        rows = small_rows(random.Random(SEED + 2))
        st['small queries'] = len(rows)
        run_corpus('small', rows, wrng, st, ex, opened)
    for k in sorted(st):
        print(f'{k}: {st[k]}')
    for k in sorted(ex):
        for e in ex[k][:3]:
            print('example', k, e)
    print(f'OPEN residual queries: {len(opened)}')
    for o in opened:
        print('OPEN', o)
    wrong = sum(v for k, v in st.items() if 'WRONG' in k)
    print('D12', 'STOP: open queries' if opened else 'no open query',
          '; WRONG YES VALUES' if wrong else '; every YES value right')


if __name__ == '__main__':
    main()
