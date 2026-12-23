r"""Phase 4b, unit G2 (docs/design-b9.md, section 14): is Delta identically zero on the noise
family of lemma B8.2, on the chains of the joint, for the R' suspects of rounds 1 to 4 of
five-vertices.yml?

Usage:
  python3 -I verification/phase4b_g2.py verification add RPRIME DIR ROUND
      Appends the R' rows of the shard files under DIR (a report artifact of five-vertices.yml)
      to RPRIME (verification/phase4b_g1_rprime.jsonl), in G1's format, ids continuing; every
      shard file must say round ROUND. Rows of that round already there are not added again.
  python3 -I verification/phase4b_g2.py verification selftest RPRIME --ids I,J,...
      On the first chain of each row given: this file's evaluator against phase4b_dopen.noisy and
      phase4b_g1.cf_prob (exact fractions, reduced modulo 2^61 - 1) at the search's own parameters
      (mode 'args', two components, seed and weights 99, the search's edges), and the
      elimination (`prob`) against the plain loop over the latents (`prob_naive`).
  python3 -I verification/phase4b_g2.py verification delta RPRIME OUT [--points K]
                                            [--ids I,J,...] [--until S]
      For each row: on every chain of the joint (phase4b_g1.chain_models), Delta = N_A D_B -
      N_B D_A for the chain models A, B with generic noise correlated through every latent that
      touches a vertex the joint needs; first at one random point modulo the Mersenne prime
      2^61 - 1, and, if that is zero, at K random points (default 3) modulo the Mersenne prime
      2^521 - 1. A row stops at its first chain with a nonzero value: that noise separates the
      pair. One JSON line per row, appended to OUT; rows already there are skipped; no new row
      starts after S seconds (default 540).
  python3 -I verification/phase4b_g2.py verification report RPRIME OUT
      Sums up OUT (the recorded output is phase4b_g2_output.txt).
  python3 -I verification/phase4b_g2.py verification strata DIR1 DIR2 ...
      Per round and stratum, from the shard files of the report artifacts DIR1, DIR2, ...: queries,
      residual, case D, W1, correlated, seconds; the noise step's memory count against the R' rows,
      shard by shard; the items out of memory; and 3 / queries over all rounds (F1.7).

The family (lemma B8.2). Each latent l whose edge touches a needed vertex gets a second
coordinate e_l in {0, 1}, independent, with law (t_l, 1 - t_l), the same in A and B. Each observed
vertex v, given the e of its latents, chooses a component j in {0, 1} with law w(v, e), and then at
each distinct argument a, independently, either keeps its own answer (probability q(v, j, e, a)[OWN])
or answers x (probability q(v, j, e, a)[x]): phase4b_dopen.noisy's mode 'args' with two components.
The parameters are the free coordinates of these laws: every law of m entries has m - 1 free
coordinates y and its last entry is 1 - sum(y). Delta is a polynomial in them with rational
coefficients; a random point draws every coordinate uniformly from the integers modulo p.

Bounds, per row (`bounds`): Delta has total degree at most 2 * (|E| + sum over the needed vertices
of (1 + k_v)), k_v the number of worlds of the joint that leave v unfixed; so a nonzero Delta
vanishes at a random point with probability at most deg / p (Schwartz-Zippel), and at all K
independent points with probability at most (deg / p)^K. Delta times the common denominator of
the chain models' constants, squared, has integer coefficients whose absolute values sum to at
most 2^L1BITS; when that is below p, Delta is zero modulo p as a polynomial only if it is zero over
the rationals. A nonzero value is a proof that Delta is not the zero polynomial.
No Lean.
"""
import ast
import glob
import json
import math
import os
import random
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction as F
import itertools

sys.path.insert(0, os.path.abspath(sys.argv[1]))
import phase4b_dopen as N  # noqa: E402
import phase4b_g1 as G1  # noqa: E402
import phase4b_oracle as O  # noqa: E402

OWN = N.OWN
PRIMES = {'61': 2 ** 61 - 1, '521': 2 ** 521 - 1}


# ------------------------------------------------------------------ round 4's rows


def add(path, dr, rnd):
    rows = G1.load(path)
    if any(r['round'] == rnd for r in rows):
        print(f'round {rnd} is already in {path}')
        return 1
    new = []
    for f in sorted(glob.glob(os.path.join(dr, 'shards', 'shard-*.json'))):
        with open(f, encoding='utf-8') as fh:
            x = json.load(fh)
        assert x['round'] == str(rnd), (f, x['round'])
        for b in x['list']:
            if b[0] == "R'":
                g, d = ast.literal_eval(b[4]), ast.literal_eval(b[5])
                new.append({'round': rnd, 'shard': x['shard'], 'stratum': G1.stratum(b[2], g, d),
                            'separated by': b[1], 'pa': b[2], 'bi': b[3], 'gamma': b[4],
                            'delta': b[5], 'line-5 pair': b[6]})
    new.sort(key=lambda r: (r['shard'], r['gamma'], r['delta'], r['line-5 pair']))
    seen = {(json.dumps(r['pa']), json.dumps(r['bi']), r['gamma'], r['delta'])
            for r in rows}
    dup = [r for r in new if (json.dumps(r['pa']), json.dumps(r['bi']), r['gamma'], r['delta'])
           in seen]
    nid = max((r['id'] for r in rows), default=-1) + 1
    for i, r in enumerate(new):
        r['id'] = nid + i
    with open(path, 'a', encoding='utf-8') as fh:
        for r in new:
            fh.write(json.dumps(r) + '\n')
    print(len(new), 'rows added; already among the earlier rounds:', len(dup),
          Counter((r['stratum'], r['separated by']) for r in new))
    return 0


# ------------------------------------------------------------------ the parameters


class RandomParams:
    """A random point of the family modulo p. Every law is drawn from its own key, so the noisy A
    and B read the same parameters."""

    def __init__(self, seed, p, dom, noisy=None):
        """noisy: for each vertex, the values its noisy answers may take (default: all of dom);
        the other values get weight 0, a subfamily of the family."""
        self.seed, self.p, self.tab = seed, p, {}
        self.dom = noisy if noisy is not None else dom

    def _law(self, key, keys):
        if key not in self.tab:
            rng = random.Random(f'{self.seed}|{key!r}')
            ys = [rng.randrange(self.p) for _ in keys[:-1]]
            self.tab[key] = dict(zip(keys, ys + [(1 - sum(ys)) % self.p]))
        return self.tab[key]

    def lat(self, i):
        return self._law(('lat', i), [0, 1])

    def w(self, v, e):
        return self._law(('w', v, e), [0, 1])

    def q(self, v, j, e, a):
        return self._law(('q', v, j, e, a), list(self.dom[v]) + [OWN])


class NoisyParams:
    """The parameters of phase4b_dopen.noisy(M, 'args', seed, edges, 2, size), exactly: for the
    self-test against that implementation."""

    def __init__(self, nm, seed, size):
        self.nm, self.seed, self.size = nm, seed, size

    def lat(self, i):
        return N.rand_law(random.Random(f'{self.seed}|latent {i}'), range(2), self.size)

    def w(self, v, e):
        return self.nm.laws[v].law('w', e)

    def q(self, v, j, e, a):
        return self.nm.laws[v].law('q', j, e, a)


# ------------------------------------------------------------------ the evaluator


class Eval:
    """P(events) in the chain model M with the noise of `prm`, modulo p (exactly if p is None).
    `edges`: the latents (bidirected edges of G) that carry a noise coordinate."""

    def __init__(self, M, prm, p, edges, noisy=None):
        """noisy: as in RandomParams; the values enumerated at an argument are then the own
        answers there and these (the others have weight 0)."""
        self.M, self.prm, self.p, self.edges = M, prm, p, set(map(tuple, edges))
        self.noisy = noisy
        self.own = [[(self.num(pr), fn) for pr, fn in M.laws[v].out] for v in range(M.G.n)]
        for v in range(M.G.n):
            assert M.laws[v].kind == 'table' and not M.laws[v].eps
        self.cache, self.fcache = {}, {}

    def num(self, x):
        x = F(x)
        if self.p is None:
            return x
        assert x.denominator % self.p
        return x.numerator * pow(x.denominator, -1, self.p) % self.p

    def red(self, x):
        return x % self.p if self.p is not None else x

    def latent(self, i):
        el = self.prm.lat(i) if tuple(self.M.G.bi[i]) in self.edges else {0: 1}
        return [((b, e), self.red(self.num(pb) * (q if self.p is None else q % self.p)))
                for pb, b in self.M.lat[i] for e, q in el.items()]

    def cands(self, v, a, b):
        """The values of positive weight at argument a: the own answers and the noisy ones."""
        key = ('c', v, a, b)
        if key not in self.fcache:
            self.fcache[key] = {self.fn(v, k, a, b) for k in range(len(self.own[v]))} | \
                set(self.noisy[v])
        return self.fcache[key]

    def fn(self, v, k, a, b):
        key = (v, k, a, b)
        if key not in self.fcache:
            self.fcache[key] = self.own[v][k][1](a, b)
        return self.fcache[key]

    def vjoint(self, v, ui, dist, vals):
        key = (v, ui, dist, vals)
        if key in self.cache:
            return self.cache[key]
        b, e = tuple(x[0] for x in ui), tuple(x[1] for x in ui)
        w = self.prm.w(v, e)
        tot = 0
        for j in (0, 1):
            qs = [self.prm.q(v, j, e, a) for a in dist]
            s = 0
            for k, (pr, _) in enumerate(self.own[v]):
                t = pr
                for a, x, q in zip(dist, vals, qs):
                    f = q.get(x, 0) + q[OWN] if self.fn(v, k, a, b) == x else q.get(x, 0)
                    t = self.red(t * f)
                s += t
            tot += w[j] * s
        self.cache[key] = tot = self.red(tot)
        return tot

    def prob(self, events):
        """`prob_naive`, with the latents summed out along the order of the vertices: a latent
        enters the state at its first needed endpoint and is summed out after its last."""
        M, G = self.M, self.M.G
        events = [(v, tuple(sorted((u, M.iota(u, y)) for u, y in s)), M.iota(v, x))
                  for v, s, x in events]
        worlds = sorted(set(s for _, s, _ in events))
        nw = len(worlds)
        wd = [dict(s) for s in worlds]
        need = G1.ancestors(G, [v for v, _, _ in events])
        order = sorted(need)
        want = defaultdict(list)
        for v, s, x in events:
            want[v].append((worlds.index(s), x))
        if any(v in wd[w] and wd[w][v] != x for v in order for w, x in want[v]):
            return 0
        keep = [sorted(set(q for w in order[k + 1:] for q in G.pa[w]) & set(order[:k + 1]))
                for k in range(len(order))]
        lats = [i for i, ed in enumerate(G.bi) if set(ed) & need]
        first = {i: min(set(G.bi[i]) & need) for i in lats}
        last = {i: max(set(G.bi[i]) & need) for i in lats}
        states = {((), ()): 1}  # (rows of the kept vertices, values of the active latents)
        kept, active = [], []
        for k, v in enumerate(order):
            intro = [i for i in lats if first[i] == v]
            if intro:
                laws = [self.latent(i) for i in intro]
                new = defaultdict(int)
                for (st, la), p in states.items():
                    for combo in itertools.product(*laws):
                        w = p
                        for _, q in combo:
                            w = self.red(w * q)
                        key = (st, la + tuple(x for x, _ in combo))
                        new[key] = self.red(new[key] + w)
                states, active = new, active + intro
            lidx = [active.index(i) for i in G.inc(v)]
            pos = [kept.index(q) for q in G.pa[v]]
            sel = [-1 if q == v else kept.index(q) for q in keep[k]]
            stay = [j for j, i in enumerate(active) if last[i] != v]
            new = defaultdict(int)
            for (st, la), p in states.items():
                ui = tuple(la[j] for j in lidx)
                la2 = tuple(la[j] for j in stay)
                args = [None if v in wd[w] else tuple(st[j][w] for j in pos) for w in range(nw)]
                dist = tuple(sorted(set(a for a in args if a is not None), key=repr))
                at = {a: i for i, a in enumerate(dist)}
                allowed = [set(M.dom[v]) for _ in dist]
                for w, x in want[v]:
                    if args[w] is not None:
                        allowed[at[args[w]]] &= {x}
                if self.noisy is not None:
                    b = tuple(x[0] for x in ui)
                    for i, a in enumerate(dist):
                        allowed[i] &= self.cands(v, a, b)
                for vals in itertools.product(*[sorted(x, key=repr) for x in allowed]):
                    pr = self.vjoint(v, ui, dist, vals) if dist else 1
                    if pr:
                        row = tuple(wd[w][v] if args[w] is None else vals[at[args[w]]]
                                    for w in range(nw))
                        key = (tuple(row if j < 0 else st[j] for j in sel), la2)
                        new[key] = self.red(new[key] + p * pr)
            states, kept, active = new, keep[k], [active[j] for j in stay]
        return self.red(sum(states.values()))

    def prob_naive(self, events):
        """phase4b_g1.cf_prob, with the noisy laws and the ring of `p`. Latents that touch no
        needed vertex are left out (their weights add up to 1)."""
        M, G = self.M, self.M.G
        events = [(v, tuple(sorted((u, M.iota(u, y)) for u, y in s)), M.iota(v, x))
                  for v, s, x in events]
        worlds = sorted(set(s for _, s, _ in events))
        nw = len(worlds)
        wd = [dict(s) for s in worlds]
        need = G1.ancestors(G, [v for v, _, _ in events])
        order = sorted(need)
        want = defaultdict(list)
        for v, s, x in events:
            want[v].append((worlds.index(s), x))
        keep = [sorted(set(q for w in order[k + 1:] for q in G.pa[w]) & set(order[:k + 1]))
                for k in range(len(order))]
        lats = [i for i, ed in enumerate(G.bi) if set(ed) & need]
        lpos = {i: k for k, i in enumerate(lats)}
        if any(v in wd[w] and wd[w][v] != x for v in order for w, x in want[v]):
            return 0
        out = 0
        for us in itertools.product(*[self.latent(i) for i in lats]):
            pu = 1
            for _, p in us:
                pu = self.red(pu * p)
            u = [x for x, _ in us]
            states = {(): pu}
            kept = []
            for k, v in enumerate(order):
                ui = tuple(u[lpos[i]] for i in G.inc(v))
                pos = [kept.index(q) for q in G.pa[v]]
                new = defaultdict(int)
                for st, p in states.items():
                    args = [None if v in wd[w] else tuple(st[j][w] for j in pos)
                            for w in range(nw)]
                    dist = tuple(sorted(set(a for a in args if a is not None), key=repr))
                    at = {a: i for i, a in enumerate(dist)}
                    allowed = [set(M.dom[v]) for _ in dist]
                    for w, x in want[v]:
                        if args[w] is not None:
                            allowed[at[args[w]]] &= {x}
                    for vals in itertools.product(*[sorted(x, key=repr) for x in allowed]):
                        row = tuple(wd[w][v] if args[w] is None else vals[at[args[w]]]
                                    for w in range(nw))
                        pr = self.vjoint(v, ui, dist, vals) if dist else 1
                        if pr:
                            full = dict(zip(kept, st))
                            full[v] = row
                            kk = tuple(full[q] for q in keep[k])
                            new[kk] = self.red(new[kk] + p * pr)
                states, kept = new, keep[k]
            out = self.red(out + sum(states.values()))
        return out


def noise_edges(G, events):
    need = G1.ancestors(G, [v for v, _, _ in events])
    return [tuple(e) for e in G.bi if set(e) & need]


def bounds(D, g, d, A, B, edges):
    """(degree bound of Delta, log2 of the bound on the sum of the absolute values of the
    integer coefficients of den^2 * Delta)."""
    G, ev = D.G, g + d
    worlds = [dict(s) for s in set(tuple(sorted(s)) for _, s, _ in ev)]
    need = G1.ancestors(G, [v for v, _, _ in ev])
    k = {v: sum(v not in w for w in worlds) for v in need}
    deg = 2 * (len(edges) + sum(1 + k[v] for v in need))
    bits = 0.0
    for M in (A, B):
        den = 1
        for L in M.lat:
            den = math.lcm(den, *[F(p).denominator for p, _ in L])
        for v in range(G.n):
            den *= math.lcm(1, *[F(p).denominator for p, _ in M.laws[v].out])
        b = math.log2(den) + len(edges) * math.log2(3)
        b += sum(math.log2(3) + k[v] * math.log2(2 * (len(M.dom[v]) + 1) - 1) for v in need)
        bits += b
    return deg, 1 + bits


# ------------------------------------------------------------------ the runs


TIERS = ('labels', 'labels and junk', 'labels and the fresh value', 'all values')


def noisy_values(tier, M, lab):
    """The values a vertex's noisy answers may take in a tier: a subfamily, except 'all values'."""
    if tier == 'all values':
        return None
    extra = {'labels': [], 'labels and junk': [None],
             'labels and the fresh value': [('L', 99)]}[tier]
    return {v: [('L', c) for c in sorted(lab[v])] + [x for x in extra if x in M.dom[v]]
            for v in range(M.G.n)}


def delta_value(A, B, g, d, edges, seed, p, noisy=None):
    prm = RandomParams(seed, p, A.dom, noisy)
    ea, eb = Eval(A, prm, p, edges, noisy), Eval(B, prm, p, edges, noisy)
    return (ea.prob(g + d) * eb.prob(d) - eb.prob(g + d) * ea.prob(d)) % p


def delta_row(row, K):
    """Tier by tier (TIERS), every chain of the joint, until one has a nonzero Delta at a point
    modulo 2^61 - 1: a nonzero value is a proof that Delta is not the zero polynomial (a subfamily
    is the polynomial with some coordinates set to 0). Only in the last tier, the whole family, does
    a chain that is zero there get K more points modulo 2^521 - 1."""
    D = G1.decider(row)
    g, d = (list(x) for x in ast.literal_eval(row['line-5 pair']))
    edges = noise_edges(D.G, g + d)
    lab = O.labels_at(D.G, g + d)
    t0 = time.time()
    res = {'id': row['id'], 'points': K, 'noise latents': len(edges)}
    deg, bits, hit, tested = 0, 0.0, None, Counter()
    for tier in TIERS:
        for c, (A, B, ce) in enumerate(G1.chain_models(D, g, d, g + d)):
            dg, bt = bounds(D, g, d, A, B, edges)
            deg, bits = max(deg, dg), max(bits, bt)
            noisy = noisy_values(tier, A, lab)
            tested[tier] += 1
            if delta_value(A, B, g, d, edges, f'G2|{row["id"]}|{tier}|61|0', PRIMES['61'], noisy):
                hit = {'tier': tier, 'chain': c, 'chain edges': ce, 'prime': '2^61 - 1',
                       'point': 0}
            elif tier == 'all values':
                for pt in range(K):
                    if delta_value(A, B, g, d, edges, f'G2|{row["id"]}|521|{pt}',
                                   PRIMES['521']):
                        hit = {'tier': tier, 'chain': c, 'chain edges': ce,
                               'prime': '2^521 - 1', 'point': pt}
                        break
            if hit:
                break
        if hit:
            break
    lp = math.log2(PRIMES['521'])
    res.update({
        'verdict': 'nonzero' if hit else 'zero at every point', 'first nonzero': hit,
        'chains tested per tier': dict(tested), 'degree bound': deg,
        'coefficient bits bound': round(bits, 1),
        'log2 of the error bound per zero chain': round(K * (math.log2(deg) - lp), 1)
        if deg else None,
        'seconds': round(time.time() - t0, 1)})
    if bits >= lp:
        res['warning'] = 'coefficient bound not below 2^521 - 1'
    return res


def delta(inp, out, opt):
    rows = G1.load(inp)
    if '--ids' in opt:
        ids = {int(x) for x in opt['--ids'].split(',')}
        rows = [r for r in rows if r['id'] in ids]
    K = int(opt.get('--points', 3))
    done = {x['id'] for x in G1.load(out)}
    t0, until = time.time(), float(opt.get('--until', 540))
    for row in rows:
        if row['id'] in done:
            continue
        if time.time() - t0 > until:
            break
        res = delta_row(row, K)
        with open(out, 'a', encoding='utf-8') as fh:
            fh.write(json.dumps(res) + '\n')
        print(json.dumps({k: v for k, v in res.items() if k != 'chains'}), flush=True)
    left = len(rows) - len({x['id'] for x in G1.load(out)} & {r['id'] for r in rows})
    print(f'{left} rows left')
    return 0 if left == 0 else 2


def selftest(inp, opt):
    """This file's evaluator against phase4b_dopen.noisy + phase4b_g1.cf_prob (exact fractions,
    reduced modulo 2^61 - 1), at the search's own parameters (mode 'args', two components,
    seed and weights 99, the search's edges); and the elimination against the naive loop."""
    rows = {r['id']: r for r in G1.load(inp)}
    pm, bad = PRIMES['61'], 0
    for i in [int(x) for x in opt['--ids'].split(',')]:
        row = rows[i]
        D = G1.decider(row)
        g, d = (list(x) for x in ast.literal_eval(row['line-5 pair']))
        edges = tuple(e for e in noise_edges(D.G, g + d)
                      if set(e) <= G1.ancestors(D.G, [v for v, _, _ in g + d]))
        A, B, ce = next(iter(G1.chain_models(D, g, d, g + d)))
        out = []
        for M in (A, B):
            nm = N.noisy(M, 'args', 99, edges, 2, 99)
            ev = Eval(M, ModOf(NoisyParams(nm, 99, 99), pm), pm, edges)
            for q in (g + d, d):
                t0 = time.time()
                ex = G1.cf_prob(nm, q)
                m = ev.prob(q)
                ok = m == ex.numerator * pow(ex.denominator, -1, pm) % pm == ev.prob_naive(q)
                bad += not ok
                out.append(ex)
                print('row', i, 'chain', ce, 'events', len(q), 'agree' if ok else 'DISAGREE',
                      f'{time.time() - t0:.1f} s', flush=True)
        de = out[0] * out[3] - out[2] * out[1]
        print('row', i, 'first chain: exact Delta at the search point',
              'nonzero' if de else 'zero', flush=True)
    print('self-test:', 'all agree' if not bad else f'{bad} DISAGREE')
    return 1 if bad else 0


class ModOf:
    """Fraction parameters reduced modulo p."""

    def __init__(self, prm, p):
        self.prm, self.p = prm, p

    def _m(self, law):
        return {k: F(x).numerator * pow(F(x).denominator, -1, self.p) % self.p
                for k, x in law.items()}

    def lat(self, i):
        return self._m(self.prm.lat(i))

    def w(self, v, e):
        return self._m(self.prm.w(v, e))

    def q(self, v, j, e, a):
        return self._m(self.prm.q(v, j, e, a))


def report(inp, out):
    rows = {r['id']: r for r in G1.load(inp)}
    res = {x['id']: x for x in G1.load(out)}
    print(f"R' rows: {len(rows)}; Delta tested: {len(res)}")
    by = Counter((rows[i]['round'], rows[i]['stratum'], x['verdict']) for i, x in res.items())
    for k in sorted(by):
        print('  round', k[0], k[1], k[2] + ':', by[k])
    print('verdicts:', dict(Counter(x['verdict'] for x in res.values())))
    nz = [x for x in res.values() if x['verdict'] == 'nonzero']
    print('first nonzero, by tier:', dict(Counter(x['first nonzero']['tier'] for x in nz)))
    print('first nonzero, by prime:', dict(Counter(x['first nonzero']['prime'] for x in nz)))
    print('first nonzero, at chain number (0 = the first chain):',
          dict(sorted(Counter(x['first nonzero']['chain'] for x in nz).items())))
    print('first nonzero, on a chain with how many latents:',
          dict(sorted(Counter(len(x['first nonzero']['chain edges']) for x in nz).items())))
    z = [x for x in res.values() if x['verdict'] != 'nonzero']
    for x in z:
        print('  zero at every point: id', x['id'], 'chains per tier',
              x['chains tested per tier'], 'degree bound', x['degree bound'],
              'log2 error bound', x['log2 of the error bound per zero chain'])
    if res:
        print('degree bound: max', max(x['degree bound'] for x in res.values()),
              '; coefficient bits bound: max', max(x['coefficient bits bound'] for x in res.values()),
              '; warnings:', sum('warning' in x for x in res.values()))
        print('seconds: total', round(sum(x['seconds'] for x in res.values())), '; max',
              max(x['seconds'] for x in res.values()))
    print('missing ids:', sorted(set(rows) - set(res))[:50])
    return 0


STRATA = ('E', 'T13', 'T22', 'O13', 'O22', 'A12', 'B14')


def strata(dirs):
    """Per stratum and round, from the shard files of the report artifacts: queries searched,
    residual, case D, R' rows, 'correlated only' rows; the noise step out of memory against the
    R' rows, shard by shard; and the bound 3 / queries over all rounds."""
    tot = Counter()
    for r, dr in enumerate(dirs, 1):
        st, lists, shards, equal = Counter(), Counter(), 0, 0
        for f in sorted(glob.glob(os.path.join(dr, 'shards', 'shard-*.json'))):
            with open(f, encoding='utf-8') as fh:
                x = json.load(fh)
            assert x['round'] == str(r), (f, x['round'])
            st.update(x['stats'])
            kinds = Counter(b[0] for b in x['list'])
            lists.update(kinds)
            shards += 1
            equal += x['stats'].get('noise step out of memory', 0) == kinds["R'"]
        print(f'round {r}: {shards} shards; noise step out of memory',
              st['noise step out of memory'], "; R' rows", lists["R'"],
              f'; shards where the two are equal: {equal} of {shards}')
        print('  rows by kind:', dict(sorted(lists.items())))
        print('  tasks out of memory', st['tasks out of memory'], '; tasks given up',
              st['tasks given up'], '; queries out of memory',
              sum(v for k, v in st.items() if k.endswith('queries out of memory')))
        for s in STRATA:
            q = st[f'{s} queries']
            if not q:
                continue
            tot[s] += q
            print(f'  {s}: queries {q}, residual {st[f"{s} residual"]}, case D {st[f"{s} case D"]},'
                  f' W1 {st[f"{s} case D: W1"]}, correlated {st[f"{s} case D: correlated"]},'
                  f' seconds {round(st[f"{s} seconds"])}')
    print('over all rounds, the sampled strata (3 / queries):')
    for s in STRATA[1:]:
        if tot[s]:
            print(f'  {s}: queries {tot[s]}, 3 / queries {3 / tot[s]:.1e}')
    print(f'  E: queries {tot["E"]} (round 1 only)')
    return 0


def main():
    args = sys.argv[2:]
    opt = {a: args[i + 1] for i, a in enumerate(args) if a.startswith('--')}
    if args and args[0] == 'strata':
        return strata(args[1:])
    if args and args[0] == 'add':
        return add(args[1], args[2], int(args[3]))
    if args and args[0] == 'selftest':
        return selftest(args[1], opt)
    if args and args[0] == 'delta':
        return delta(args[1], args[2], opt)
    if args and args[0] == 'report':
        return report(args[1], args[2])
    raise SystemExit(__doc__)


if __name__ == '__main__':
    sys.exit(main())
