r"""Phase 4b, unit B5 (docs/design-phase4b.md, section "B5"): D12's residual queries, sorted by
lemma J of the paper proof of conjecture R.

Usage: python3 -I verification/phase4b_r_cases.py verification [--range A B]   (13 minutes)
  --range A B: only the residual queries A to B - 1, in corpus order (to run in parts).
  The recorded output is phase4b_r_cases_output.txt.

For each residual query of D12's corpus, the pair (gamma', delta') that line 5 receives is
taken, and for every failed Definition 6 pair of the joint gamma' and delta' the chain models
of the check's completeness (W3's construction, phase4_complete.Countermodels, names from the
joint) are built without noise, with c = false and c = true. It checks, exactly:
  * the facts lemma J takes from Lean (prob_model0_false, prob_model0_true_ge): the joint has
    probability 0 with c = false and a positive one with c = true;
  * lemma J's hypothesis: delta' has a positive probability with c = false.
The port draws its last bit with probability p (p = 0, 1 here). Its success bits are XORs of
the edge bits where Lean's are equalities, so its c is Lean's c up to the parity of the chain:
the model with c = false is the one (p = 0 or p = 1) in which the joint has probability 0. A
chain where not exactly one of the two gives the joint 0 is counted, and not used.
A query with some chain that meets the hypothesis is in case J: lemma J proves it not
identifiable. The others are in case D. There the chain models are tried again with noise
1/1000 (for the failed pairs of the joint and of delta'), and checked as a witness exactly:
case D-chain if one is a witness (lemma D-chain, argued), case D-open otherwise. D-open is
where the proof of R has no lemma; for those, D12's witness search (find_witness: W1, W1+,
W3, W4) is run again here, with a seed of its own, and the generator that succeeds is
counted. D12's 18 W4 cases
(phase4b_w4_lean.CASES) are located among them.
"""
import os
import random
import sys
from collections import Counter
from fractions import Fraction as F

sys.path.insert(0, os.path.abspath(sys.argv[1]))
import phase4b_oracle as O  # noqa: E402
import phase4b_w4_lean as W  # noqa: E402

P = O.P


def case_of(D, g, d):
    """'J' with the first chain that meets lemma J's hypothesis, or 'D'; and the number of
    chains, and whether the Lean facts held on every chain."""
    chains, facts = 0, True
    for bad, ms in O.w3_models(D, g, d, g + d, F(0), (F(0), F(1))):
        chains += 1
        # the port's success bits are XORs where Lean's are equalities, so its c is Lean's c
        # up to the parity of the chain: m0 is the model in which the joint has probability 0
        m0, m1 = (ms[F(1)], ms[F(0)]) if ms[F(1)].prob(g + d) == 0 else (ms[F(0)], ms[F(1)])
        ok = m0.prob(g + d) == 0 and m1.prob(g + d) > 0
        facts &= ok
        if ok and m0.prob(d) > 0:
            return 'J', chains, facts
    return 'D', chains, facts


def noisy_chain_witness(D, g, d, eps=F(1, 1000)):
    """Case D, sub-case D-chain: the chain models of a failed pair of the joint or of delta'
    with noise eps, c = false against c = true (p = 1 against p = 0), are a witness
    (O.verify_pair: the same P*, positive, delta' possible, different conditionals)."""
    for q in (g + d, d):
        for bad, ms in O.w3_models(D, g, d, q, eps, (F(0), F(1))):
            if O.verify_pair(ms[F(0)], ms[F(1)], g, d)[0]:
                return 'joint' if q is not d else 'delta'
    return None


def main():
    lo, hi = 0, 10 ** 9
    if '--range' in sys.argv:
        i = sys.argv.index('--range')
        lo, hi = int(sys.argv[i + 1]), int(sys.argv[i + 2])
    rows = [('d9', r['G'], r['g'], r['d']) for r in O.d9_rows()]
    rows += [('small', G, g, d) for (G, g, d) in O.small_corpus()]
    w4 = {(tuple(map(tuple, c[0])), tuple(map(tuple, c[1])), repr(c[2]), repr(c[3]))
          for c in W.CASES}
    st, ex, deciders = Counter(), {}, {}
    rng = random.Random(O.SEED + 13)
    seen = 0
    for name, G, g, d in rows:
        D = deciders.setdefault((tuple(G.pa), tuple(G.bi)), O.Decider(G))
        verdict, how, pair, _ = D.decide(g, d)
        if how != 'residual':
            continue
        seen += 1
        if not lo < seen <= hi:
            continue
        g1, d1 = pair
        case, chains, facts = case_of(D, g1, d1)
        st[f'{name} residual'] += 1
        st[f'{name} case {case}'] += 1
        if case == 'D':
            sub = noisy_chain_witness(D, g1, d1)
            case = 'D-chain' if sub else 'D-open'
            st[f'{name} case {case}' + (f' ({sub})' if sub else '')] += 1
            if case == 'D-open':
                w = O.find_witness(D, g1, d1, (g1, d1), rng)
                st[f'{name} case D-open, witnessed here by {w[0] if w else None}'] += 1
        st['chains built'] += chains
        st['Lean facts fail on some chain'] += not facts
        st[f'{name} no chain built'] += chains == 0
        if (tuple(G.pa), tuple(G.bi), repr(g), repr(d)) in w4:
            st[f'W4 cases in case {case}'] += 1
        key = (name, case)
        size = (G.n + len(G.bi), len(g1) + len(d1))
        if key not in ex or size < ex[key][0]:
            ex[key] = (size, G.pa, G.bi, g1, d1)
    for k in sorted(st):
        print(f'{k}: {st[k]}')
    for k in sorted(ex):
        print('smallest', k, ex[k][1:])


if __name__ == '__main__':
    main()
