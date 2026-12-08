r"""Phase 4b, check D13 (docs/design-phase4b.md, Progress v4.406): the queries of D12 whose
witness needed value sets two larger than the labels (W1+), with every value set of size
exactly two.

Usage: python3 -I verification/phase4b_binary.py verification      (about 11 minutes)
  The recorded output is phase4b_binary_output.txt. An optional second argument names a
  cache file for the replay of (a), a development aid; the recorded run does not use it.

(a) The list. D12 (phase4b_oracle.py) is replayed exactly: the same corpora, in the same
    order, with the same random stream for the witness search, so each NO query gets the
    witness it got in D12's recorded run. The queries witnessed by W1+ are kept.

(b) Each of them is decided with binary values (every observed vertex has the values 0 and
    1; the labels 0 and 1 are those values), by two certificates:
    * binary YES, a case split. For a set S of variables of the query (actual-world
      vertices, or variables of the check), P(q) is the sum over the 2^|S| values s of
      P(q and S = s), exactly, since every variable has two values. For each s, with
      D_s = delta and S = s, N_s = gamma and delta and S = s:
        - one live case: if D_s is zeroQ for every s but one, P(gamma | delta) is
          P(gamma | D_s) in every binary model, and decide (sound for every set of values)
          is run on (gamma, D_s);
        - zeroQ(D_s): both terms are 0;
        - gamma implied (S2 drops every event of gamma given D_s): N_s = D_s;
        - zeroQ(N_s): N_s = 0;
        - otherwise the check must pass on N_s.
      The conditional is identifiable with binary values when every nonzero s is implied
      (value 1), or every nonzero s gives N_s = 0 (value 0), or the check passes on every
      nonzero D_s and on every N_s that is neither implied nor zeroQ. The check (the port of
      Ctf.ctfCheck) and decide speak of every set of values, so of the binary ones too.
      Each YES is checked in random binary models, exactly: its value, computed from P*
      (phase4_checks.ctfid on the cases), against the direct conditional.
    * binary NO: W1 with every value set {0, 1} (a random model and its two recouplings,
      with noise), checked as in D12: the same P*, positive observed laws, delta possible
      in both, different conditionals.
    A query with a binary YES is identifiable with two values and not with three (D12's
    witness): a suspected finding on the binary question, as D11's query (15, 3).

(c) The same binary-YES test, splitting on actual-world vertices only, on every NO query of
    D12 (not only the W1+ ones), with the same check of values, as a count: W1 already
    gives a third value to a vertex that carries both labels.
"""
import itertools
import os
import pickle
import random
import sys
import time
from collections import Counter
from fractions import Fraction as F

sys.path.insert(0, os.path.abspath(sys.argv[1]))
import phase4b_oracle as O  # noqa: E402

P, R = O.P, O.R


def replay(cache=None):
    """D12's NO queries in order, with the witness kind each got in D12's run. With a cache
    file (a development aid, not used for the recorded output), the list is read from it or
    written to it."""
    if cache and os.path.exists(cache):
        with open(cache, 'rb') as fh:
            rows = pickle.load(fh)
        deciders = {}
        out = []
        for (name, pa, bi, g, d, how, pair, w) in rows:
            G = P.ADMG(len(pa), pa, bi)
            D = deciders.setdefault((tuple(G.pa), tuple(G.bi)), O.Decider(G))
            out.append((name, D, g, d, how, pair, w))
        return out
    wrng = random.Random(O.SEED + 1)
    out = []
    for name, rows in (('d9', O.d9_rows()), ('small', O.small_rows(random.Random(O.SEED + 2)))):
        deciders = {}
        for r in rows:
            G, g, d = r['G'], r['g'], r['d']
            D = deciders.setdefault((tuple(G.pa), tuple(G.bi)), O.Decider(G))
            verdict, how, pair, _ = D.decide(g, d)
            if verdict == 'NO':
                w = O.find_witness(D, g, d, pair, wrng)
                out.append((name, D, g, d, how, pair, w[0] if w else None))
    if cache:
        with open(cache, 'wb') as fh:
            pickle.dump([(r[0], r[1].G.pa, r[1].G.bi) + r[2:] for r in out], fh)
    return out


def split_vars(D, g, d, full=True):
    """Candidate split variables: the actual-world vertices, then (if full) the variables
    of the check of the joint query (vertex, minimized subscript)."""
    G = D.G
    cand = [(v, ()) for v in range(G.n)]
    if not full:
        return cand
    ch = O.C.Check(D.CG, [(v, dict(s), x) for (v, s, x) in g + d])
    ch.run()
    for (w, t) in ch.vars:
        k = (w, tuple(sorted(t)))
        if k not in cand:
            cand.append(k)
    return cand


def binary_yes(D, g, d, full=True):
    """A binary-YES certificate for P(g | d): (S, kind of each live case) or None."""
    G = D.G
    cand = split_vars(D, g, d, full)
    for k in range(0, 4):
        for S in itertools.combinations(cand, k):
            live = []
            for s in itertools.product((0, 1), repeat=k):
                extra = [(v, t, x) for (v, t), x in zip(S, s)]
                Ds = R.norm(G, d + extra)
                if Ds is None:
                    continue
                Ds = sorted(set(Ds))
                if D.check(Ds) != 'zero':
                    live.append((s, Ds, extra))
            if not live:
                continue
            if k > 0 and len(live) == 1:
                s, Ds, _ = live[0]
                verdict, how, pair, _ = D.decide(g, Ds)
                if verdict == 'YES':
                    return S, [(s, 'decide', Ds, (how, pair))]
            kinds = []
            for s, Ds, extra in live:
                Ns = R.norm(G, g + d + extra)
                if Ns is None or D.check(sorted(set(Ns))) == 'zero':
                    kinds.append((s, 'zero', Ds, None))
                    continue
                gs = R.norm(G, g)
                if gs is not None and not D.drop_implied(sorted(set(gs)), Ds):
                    kinds.append((s, 'implied', Ds, None))
                    continue
                Ns = sorted(set(Ns))
                if D.check(Ns) != 'ok':
                    kinds = None
                    break
                kinds.append((s, 'check', Ds, Ns))
            if kinds is None:
                continue
            ks = set(x[1] for x in kinds)
            if ks == {'implied'} or ks == {'zero'}:
                return S, kinds
            if all(D.check(Ds) == 'ok' for _, _, Ds, _ in kinds):
                return S, kinds
    return None


def cert_value(D, kinds, M):
    if kinds[0][1] == 'decide':
        how, pair = kinds[0][3]
        return O.yes_value(D, how, pair, M)
    num, den = F(0), F(0)
    if set(x[1] for x in kinds) == {'implied'}:
        return F(1)
    if set(x[1] for x in kinds) == {'zero'}:
        return F(0)
    for _, kind, Ds, Ns in kinds:
        pd = P.ctfid(D.G, Ds, M)
        den += pd
        num += pd if kind == 'implied' else P.ctfid(D.G, Ns, M) if kind == 'check' else 0
    return num / den


def binary_models(G, rng, eps):
    dom = [(0, 1)] * G.n
    lat = [[(p, i) for i, p in enumerate(O.rand_law(rng, 2))] for _ in G.bi]
    base = []
    for v in range(G.n):
        args = list(itertools.product(*[dom[q] for q in G.pa[v]]))
        us = list(itertools.product(*[range(2) for _ in G.inc(v)]))
        outs = []
        for p in O.rand_law(rng, 3):
            tab = {(a, u): rng.choice(dom[v]) for a in args for u in us}
            outs.append((p, lambda a, u, tab=tab: tab[(a, u)]))
        base.append(O.Law('table', dom[v], outs))
    out = {}
    for kind in ('orig', 'indep', 'quant'):
        laws = [b if kind == 'orig' else O.Law(kind, dom[v], base=b) for v, b in enumerate(base)]
        out[kind] = O.Model(G, dom, lat, [lw.noisy(eps) for lw in laws], lambda v, x: x)
    return out


def binary_no(G, g, d, rng, tries=24):
    for eps in (F(1, 10), F(1, 1000)):
        for _ in range(tries):
            ms = binary_models(G, rng, eps)
            for a, b in (('orig', 'indep'), ('orig', 'quant'), ('indep', 'quant')):
                ok, why, c1, c2 = O.verify_pair(ms[a], ms[b], g, d)
                if ok:
                    return (a, b, str(eps), str(c1), str(c2))
    return None


def verify_yes(D, g, d, kinds, n=10):
    """Compare the certificate's value with the direct conditional in random binary models;
    returns (all right, number of models where delta is possible)."""
    vals = []
    mr = random.Random(O.SEED + 6)
    for _ in range(n):
        M = P.SCM(D.G, mr)
        if M.prob(d) == 0:
            continue
        vals.append(cert_value(D, kinds, M) == M.prob(g + d) / M.prob(d))
    return all(vals), len(vals)


def size(G, g, d):
    return (len(g) + len(d), sum(len(p) for p in G.pa) + len(G.bi))


def main():
    t0 = time.time()
    rows = replay(sys.argv[2] if len(sys.argv) > 2 else None)
    st = Counter()
    print('(a) D12 replayed:', len(rows), 'NO queries;',
          dict(sorted(Counter((r[0], r[6]) for r in rows).items())))
    w1p = [r for r in rows if r[6] == 'W1+']
    print('(b) the queries witnessed by W1+:', len(w1p))
    rng = random.Random(O.SEED + 5)
    found = []
    for name, D, g, d, how, pair, _ in w1p:
        yes = binary_yes(D, g, d) or (binary_yes(D, *pair) if pair else None)
        if yes:
            S, kinds = yes
            right, n = verify_yes(D, g, d, kinds)
            st['binary YES' + ('' if right and n else ' VALUE NOT CONFIRMED')] += 1
            found.append((name, D.G.pa, D.G.bi, g, d, how, S,
                          [(s, k) for s, k, _, _ in kinds], n))
            continue
        no = binary_no(D.G, g, d, rng)
        if no:
            st['binary NO (witness)'] += 1
        else:
            st['binary OPEN'] += 1
            print('    binary open:', name, D.G.pa, D.G.bi, g, d, how)
    for k in sorted(st):
        print(f'    {k}: {st[k]}')
    found.sort(key=lambda f: size(P.ADMG(len(f[1]), f[1], f[2]), f[3], f[4]))
    for f in found:
        print('    identifiable with two values, not with three:', f[:6])
        print('        split on', f[6], 'cases', f[7], 'checked in', f[8], 'binary models')
    print('(c) the binary-YES test (split on actual-world vertices) on every NO query of D12')
    st2 = Counter()
    ex2 = {}
    for name, D, g, d, how, pair, w in rows:
        yes = binary_yes(D, g, d, False) or (binary_yes(D, *pair, False) if pair else None)
        if not yes:
            st2[(name, how, 'no binary YES')] += 1
            continue
        right, n = verify_yes(D, g, d, yes[1])
        kind = 'binary YES' + ('' if right and n else ' VALUE NOT CONFIRMED')
        st2[(name, how, kind)] += 1
        key = (how, kind)
        if key not in ex2 or size(D.G, g, d) < size(ex2[key][1].G, ex2[key][2], ex2[key][3]):
            ex2[key] = (name, D, g, d, yes)
    for k in sorted(st2):
        print(f'    {k}: {st2[k]}')
    for key in sorted(ex2):
        name, D, g, d, (S, kinds) = ex2[key]
        print('    smallest', key, ':', name, D.G.pa, D.G.bi, g, d, 'split on', S,
              [(s, k) for s, k, _, _ in kinds])
    print(f'seconds: {int(time.time() - t0)}')


if __name__ == '__main__':
    main()
