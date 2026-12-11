r"""Phase 4b, unit B8 (docs/design-phase4b.md, section "B8"): case D-open. The chain models with
noise that is not uniform, on the case-D residual queries of D12's corpus.

Usage: python3 -I verification/phase4b_dopen.py verification dopen            (about 2 minutes)
       python3 -I verification/phase4b_dopen.py verification lattice K M
       python3 -I verification/phase4b_dopen.py verification rescue K M
  K M: only the queries whose index is K modulo M. Recorded output: phase4b_dopen_output.txt.

A and B are the chain models of the joint (phase4b_r_cases.py) without noise, B the one in
which the joint has probability 0. H is G with only the latents (bidirected edges) that the
chain uses. Delta = N_A D_B - N_B D_A, as in B7. All arithmetic is exact.

`dopen`, the 139 D-open queries:
  1. Independent noise: the noise at a vertex reads no latent, and no other vertex's noise.
     Three families: 'rates' (a rate per vertex, uniform law), 'laws' (a rate and a law of
     response functions per vertex), 'args' (the same, where the noisy response may also
     keep the vertex's own answer at some arguments). Delta is a polynomial in the
     parameters. 'laws' and 'args' use a mixture of two product laws: Delta is quadratic in
     each vertex's law and product laws span all laws, so Delta is the zero polynomial on
     every law iff it is on these mixtures. It is evaluated at one random point (integers up
     to 10^6): nonzero is a proof; zero is a proof up to a chance of about 1/10^4 per test
     (Schwartz-Zippel), and is then certified by idcStarA (D12's Decider) saying YES on H
     (lemma B8.1). Every chain of every query is tested.
  2. Correlated noise: in addition, each latent of G gets a second, independent coordinate,
     which the noise reads. The pair is checked as a witness by D12's verify_pair: the same
     P*, positive, delta' possible, different conditionals.
  3. Joint rescue (lemma B8.4), see `rescue`; the models of the certificate, with rescue
     probability 1/4 and uniform noise 1/1000, are checked by verify_pair too.
  4. The two examples of section B8.3, with the conditionals 1 - eps and 0.
`lattice`, every case-D query of the small corpus, every chain, and every set E of bidirected
  edges with H's edges <= E <= G's: noise correlated through E's latents separates (Delta
  != 0) against idcStarA's answer on the graph with edges E. 'sep' with YES would contradict
  idcStarA_sound (lemma B8.1), and stops the run.
`rescue`, every case-D query: is there a joint rescue? R is one vertex, or both ends of one
  bidirected edge. The value sets have a fresh value * (the port's label 99), at whose
  arguments every vertex answers uniformly; it occurs only in a rescue. A rescue response
  is a constant, or 'T', the vertex's own table with every success bit 1. Condition:
  P_B[R](delta' and not gamma') > 0. With it, r = P_B[R](gamma' | delta') < 1 is the
  conditional of B for every rescue probability > 0, while A's tends to 1 (fact (a) of B7.2,
  checked here on every chain).
"""
import itertools
import os
import random
import sys
import time
from collections import Counter
from fractions import Fraction as F

sys.path.insert(0, os.path.abspath(sys.argv[1]))
import phase4b_oracle as O  # noqa: E402
import phase4b_r_cases as RC  # noqa: E402

OWN, STAR, QUIET = 'own', ('L', 99), 'quiet'  # None is a value: the models' junk
DEC = {}


def decider(pa, bi):
    key = (tuple(map(tuple, pa)), tuple(bi))
    if key not in DEC:
        DEC[key] = O.Decider(O.P.ADMG(len(pa), [list(p) for p in pa], list(bi)))
    return DEC[key]


def rand_law(rng, keys, size):
    w = [rng.randint(1, size) for _ in keys]
    return {k: F(x, sum(w)) for k, x in zip(keys, w)}


class Noisy(O.Law):
    """A vertex's own law (of the chain model) with generic noise. The latents of the wrapped
    model are pairs (the chain's bit, the noise coordinate); the own law reads the first, the
    noise the second. With the noise coordinates e, the noise is the mixture of components
    j, each a product over the arguments a of laws q(j, e, a), or the own law (OWN)."""

    def __init__(self, own, dom, v, mode, seed, comps, size):
        super().__init__('noisy', dom)
        self.own, self.v, self.mode, self.seed = own, v, mode, seed
        self.comps, self.size, self.tab = comps, size, {}

    def law(self, *key):
        if key not in self.tab:
            rng = random.Random(f'{self.seed}|{self.v}|{key}')
            if key[0] == 'w':
                keys = list(range(self.comps)) + ([] if self.mode == 'args' else [OWN])
                self.tab[key] = rand_law(rng, keys, self.size)
            elif self.mode == 'rates':
                self.tab[key] = {x: F(1, len(self.dom)) for x in self.dom}
            else:
                keys = list(self.dom) + ([OWN] if self.mode == 'args' else [])
                self.tab[key] = rand_law(rng, keys, self.size)
        return self.tab[key]

    def _joint0(self, u, args, vals):
        b, e = tuple(x[0] for x in u), tuple(x[1] for x in u)
        tot = F(0)
        for j, w in self.law('w', e).items():
            if j == OWN:
                tot += w * self.own.joint(b, args, vals)
                continue
            qs = [self.law('q', j, e, a) for a in args]
            keeps = itertools.product((0, 1), repeat=len(args)) if self.mode == 'args' else \
                [(0,) * len(args)]
            for keep in keeps:  # the arguments at which the noisy response is the own one
                pr = w
                for t, q, x in zip(keep, qs, vals):
                    pr *= q[OWN] if t else q[x]
                o = [i for i, t in enumerate(keep) if t]
                if o:
                    pr *= self.own.joint(b, tuple(args[i] for i in o),
                                         tuple(vals[i] for i in o))
                tot += pr
        return tot


def noisy(M, mode, seed, edges=(), comps=2, size=10 ** 6):
    """The chain model M with generic noise, correlated through the latents of `edges`."""
    G, lat = M.G, []
    for i, L in enumerate(M.lat):
        el = rand_law(random.Random(f'{seed}|latent {i}'), range(2), size) \
            if G.bi[i] in edges else {0: F(1)}
        lat.append([(p * q, (b, e)) for p, b in L for e, q in el.items()])
    laws = [Noisy(M.laws[v], M.dom[v], v, mode, seed, comps, size) for v in range(G.n)]
    return O.Model(G, M.dom, lat, laws, M.iota)


def separates(A, B, g, d):
    return A.prob(g + d) * B.prob(d) != B.prob(g + d) * A.prob(d)


# ------------------------------------------------------------------ joint rescue


class Rescue(O.Law):
    """A vertex's own law (of the chain model), uniform at the arguments that contain STAR;
    when the coin (the second coordinate of latent number `pos` of the vertex, or every
    time if pos is None) is 1 and resp is not QUIET, the response resp instead."""

    def __init__(self, own, dom, resp, pos, noise):
        super().__init__('rescue', dom, eps=noise)  # O.Law.joint mixes in uniform noise
        self.own, self.resp, self.pos = own, resp, pos

    def _joint0(self, u, args, vals):
        b = tuple(x[0] for x in u)
        on = self.resp != QUIET and (self.pos is None or u[self.pos][1] == 1)
        pr, o = F(1), []
        for i, (a, x) in enumerate(zip(args, vals)):
            if on and self.resp != 'T':
                pr *= self.resp == x
            elif STAR in a:
                pr *= F(1, len(self.dom))
            elif on:  # the table, with every success bit 1
                us = itertools.product((0, 1), repeat=len(u))
                good = (y for w in us for _, f in self.own.out
                        if (y := f(a, w)) is not None)
                pr *= next(good, None) == x
            else:
                o.append(i)
        if o and pr:
            pr *= self.own.joint(b, tuple(args[i] for i in o), tuple(vals[i] for i in o))
        return pr


def rescued(M, resp, edge=None, eps=None, noise=F(0)):
    """M with the responses resp (vertex -> value or 'T'): every time, or, with eps, when a
    coin of probability eps on the latent of `edge` falls 1."""
    G, lat, laws = M.G, [], []
    for i, L in enumerate(M.lat):
        coin = [(1 - eps, 0), (eps, 1)] if eps is not None and G.bi[i] == edge else [(F(1), 0)]
        lat.append([(p * q, (b, e)) for p, b in L for q, e in coin])
    for v in range(G.n):
        pos = G.inc(v).index(G.bi.index(edge)) if eps is not None and v in resp else None
        laws.append(Rescue(M.laws[v], M.dom[v], resp.get(v, QUIET), pos, noise))
    return O.Model(G, M.dom, lat, laws, M.iota)


def find_rescue(A, B, g, d):
    """A joint rescue (R, responses, r) of the chain (A, B), |R| and then r least, or None."""
    G, best = B.G, None
    assert STAR in B.dom[0] and all(STAR in x for x in B.dom)
    qa, qb = rescued(A, {}), rescued(B, {})
    assert qb.prob(d) == 0 and qa.prob(g + d) == qa.prob(d) > 0, 'fact (a) or case D fails'
    for R in [(v,) for v in range(G.n)] + list(G.bi):
        if best and len(best[0]) < len(R):
            break
        for x in itertools.product(*[B.dom[v] + ('T',) for v in R]):
            m = rescued(B, dict(zip(R, x)))
            p = m.prob(d)
            if p:
                r = m.prob(g + d) / p
                if r < 1 and (best is None or r < best[2]):
                    best = (R, dict(zip(R, x)), r)
    return best


# ------------------------------------------------------------------ the corpus


def case_d(small_only=False):
    """The case-D residual queries: (name, G, gamma', delta', Decider)."""
    rows = [] if small_only else [('d9', r['G'], r['g'], r['d']) for r in O.d9_rows()]
    rows += [('small', G, g, d) for (G, g, d) in O.small_corpus()]
    for name, G, g, d in rows:
        D = decider(G.pa, G.bi)
        _, how, pair, _ = D.decide(g, d)
        if how == 'residual' and RC.case_of(D, *pair)[0] == 'D':
            yield name, G, pair[0], pair[1], D


def chains(D, g, d):
    """(A, B, the chain's edges) for each chain of the joint, one at a time (the response
    functions read the generator's current chain, see B7)."""
    for _, ms in O.w3_models(D, g, d, g + d, F(0), (F(0), F(1))):
        A, B = (ms[F(0)], ms[F(1)]) if ms[F(1)].prob(g + d) == 0 else (ms[F(1)], ms[F(0)])
        yield A, B, [e for e, L in zip(D.G.bi, A.lat) if len(L) > 1]


def dopen():
    st, ex, seen = Counter(), {}, -1
    for name, G, g, d, D in case_d():
        if RC.noisy_chain_witness(D, g, d):
            continue
        seen += 1
        st[f'{name}: D-open queries'] += 1
        corr = False
        for A, B, used in chains(D, g, d):
            kind = f'chain with {len(used)} latents' if used else 'chain at one vertex'
            v, how = decider(G.pa, used).decide(g, d)[:2]
            for mode in ('rates', 'laws', 'args'):
                sep = separates(noisy(A, mode, seen), noisy(B, mode, seen), g, d)
                st[f'1. {kind}: independent noise ({mode}): '
                   f'{"Delta != 0" if sep else "Delta = 0"}, idcStarA on H: {v} {how}'] += 1
                assert not (sep and v == 'YES'), ('STOP: B8.1 contradicted', G.pa, G.bi, g, d)
            if not corr:
                MA, MB = [noisy(M, 'laws', seen, G.bi, 1, 9) for M in (A, B)]
                corr = O.verify_pair(MA, MB, g, d)[0]
        st['2. ' + name + ': correlated noise ' + ('is a witness' if corr else 'NO WITNESS')] += 1
        best = None
        for A, B, used in chains(D, g, d):
            r = find_rescue(A, B, g, d)
            if r and len(r[0]) == 2 and (best is None or r[2] < best[2]):
                best = r
                ok, _, c1, c2 = O.verify_pair(*[
                    rescued(M, r[1], r[0], F(1, 4), F(1, 1000)) for M in (A, B)], g, d)
                note = (f"r = {r[2]}, through a latent the chain "
                        f"{'uses' if r[0] in used else 'does not use'}, "
                        f"{'verified witness' if ok else 'NOT VERIFIED'}")
        st['3. ' + name + ': joint rescue: ' + (note if best else 'NONE')] += 1
        if best:
            t = ', '.join(sorted('table' if x == 'T' else 'fresh value' if x == STAR else 'value'
                                 for x in best[1].values()))
            st['3. responses: ' + t] += 1
            ex.setdefault(t, (G.pa, G.bi, g, d, best[1]))
    examples()
    return st, ex


def examples():
    """Section B8.3: (the graph's bidirected edges, gamma', delta', the rescue)."""
    for bi, g, d, resp in (
            ([(0, 2)], [(2, (), 0)], [(1, (), 0), (1, ((0, 0),), 0)], {0: ('L', 0), 2: STAR}),
            ([(0, 1), (0, 2)], [(2, (), 0)], [(0, (), 0), (1, ((0, 1),), 0)],
             {0: ('L', 0), 2: STAR})):
        D, eps = decider([(), (0,), ()], bi), F(1, 10)
        for A, B, used in chains(D, g, d):
            MA, MB = rescued(A, resp, (0, 2), eps), rescued(B, resp, (0, 2), eps)
            print(f'4. V0 -> V1, {bi}, {g} given {d}, chain through {used or "V1 alone"}, rescue '
                  f'{resp} at eps = {eps}: P(delta) = {MA.prob(d)}, {MB.prob(d)}; conditionals '
                  f'{MA.prob(g + d) / MA.prob(d)}, {MB.prob(g + d) / MB.prob(d)}; the same P*: '
                  f'{MA.interventional() == MB.interventional()}')
            break


def part(rows, k, m):
    return (r for i, r in enumerate(rows) if i % m == k)


def lattice(k, m):
    st, ex = Counter(), {}
    for name, G, g, d, D in part(case_d(True), k, m):
        for A, B, used in chains(D, g, d):
            rest = [e for e in G.bi if e not in used]
            for n in range(len(rest) + 1):
                for extra in itertools.combinations(rest, n):
                    E = [e for e in G.bi if e in used or e in extra]
                    v, how = decider(G.pa, E).decide(g, d)[:2]
                    sep = any(separates(*[noisy(M, 'laws', s, E, s, 10 ** 4) for M in (A, B)],
                                        g, d) for s in ((1,) if v == 'YES' else (1, 2)))
                    where = 'E = H' if not extra else 'E = G' if n == len(rest) else 'between'
                    key = f'lattice, {where}: idcStarA {v} {how}, ' + \
                        ('separates' if sep else 'Delta = 0')
                    st[key] += 1
                    assert not (sep and v == 'YES'), ('STOP', G.pa, E, g, d)
                    if v == 'NO' and not sep:
                        ex.setdefault(key, (G.pa, G.bi, E, g, d))
    return st, ex


def rescue(k, m):
    st, ex = Counter(), {}
    for name, G, g, d, D in part(case_d(), k, m):
        best = None
        for A, B, used in chains(D, g, d):
            r = find_rescue(A, B, g, d)
            if r and (best is None or (len(r[0]), r[2]) < (len(best[0]), best[2])):
                best = r
            if best and len(best[0]) == 1:
                break
        sub = 'D-chain' if RC.noisy_chain_witness(D, g, d) else 'D-open'
        key = f'rescue, {name} {sub}: ' + ('none' if best is None else
                                           'one vertex' if len(best[0]) == 1 else
                                           'two vertices sharing a latent')
        st[key] += 1
        ex.setdefault(key, (G.pa, G.bi, g, d, best))
    return st, ex


def main():
    t0, what = time.time(), sys.argv[2]
    st, ex = dopen() if what == 'dopen' else \
        {'lattice': lattice, 'rescue': rescue}[what](int(sys.argv[3]), int(sys.argv[4]))
    for k in sorted(st):
        print(f'{k}: {st[k]}')
    for k in sorted(ex):
        print('example', k, ex[k])
    print(f'{time.time() - t0:.0f} s', file=sys.stderr)


if __name__ == '__main__':
    main()
