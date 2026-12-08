r"""Phase 4b, check C2 (docs/design-phase4b.md, Progress v4.411): D13's 34 queries that are
identifiable with two values and not with three, sorted into trivial and non-trivial.

Usage: python3 -I verification/phase4b_binary_sort.py verification      (about a minute)
  The recorded output is phase4b_binary_sort_output.txt. The 34 queries are read from
  D13's recorded output, phase4b_binary_output.txt.

For each query, D13's binary-YES certificate is rebuilt (phase4b_binary.binary_yes, on the
query or on the pair line 5 receives, as in D13) and its value read off:
  * **0, trivial**: every live case of the split is zeroQ on gamma and delta (kind 'zero'),
    or the one live case is decided YES with value 0 ('decide', how 'zero'). With binary
    values the conditional is then 0 in every model where delta is possible: the values of
    the split variables are exhausted, and in each case gamma contradicts delta. This is
    the mechanism of D13's smallest example.
  * **1**: every live case implies gamma ('implied'), or the one live case is decided YES
    with value 1 ('decide', how 'one'). The conditional is 1 in every binary model.
  * **a formula**: the value is a ratio of check formulas over the live cases ('check'),
    or line 5's ratio on the one live case ('decide', how 'line5'). It depends on the
    model.
The value is then computed, from P*, in 40 random binary models, and compared with the
direct conditional, exactly: it must agree, and for 'a formula' the values are listed
(how many models give 0, 1, or a value strictly between).
"""
import ast
import os
import random
import sys
from collections import Counter
from fractions import Fraction as F

sys.path.insert(0, os.path.abspath(sys.argv[1]))
import phase4b_binary as B  # noqa: E402

O, P = B.O, B.P
TAG = 'identifiable with two values, not with three: '


def queries(path):
    out = []
    with open(path, encoding='utf-8') as fh:
        for ln in fh:
            if TAG in ln:
                out.append(ast.literal_eval(ln.split(TAG, 1)[1].strip()))
    return out


def certificate(D, g, d):
    yes = B.binary_yes(D, g, d)
    if yes:
        return yes
    _, _, pair, _ = D.decide(g, d)
    return B.binary_yes(D, *pair) if pair else None


def kind(kinds):
    ks = set(k for _, k, _, _ in kinds)
    if ks == {'decide'}:
        how = kinds[0][3][0]
        return {'zero': '0', 'one': '1'}.get(how, 'a formula'), f'decide ({how})'
    if ks == {'zero'}:
        return '0', 'every case zero'
    if ks == {'implied'}:
        return '1', 'every case implied'
    return 'a formula', 'cases ' + '+'.join(sorted(ks))


def main():
    path = os.path.join(os.path.abspath(sys.argv[1]), 'phase4b_binary_output.txt')
    rows = queries(path)
    print(f'{len(rows)} queries read from phase4b_binary_output.txt')
    st, groups = Counter(), {'0': [], '1': [], 'a formula': []}
    for (name, pa, bi, g, d, how) in rows:
        G = P.ADMG(len(pa), pa, bi)
        D = O.Decider(G)
        cert = certificate(D, g, d)
        assert cert, f'no binary-YES certificate for {g} | {d}'
        S, kinds = cert
        val, why = kind(kinds)
        mr = random.Random(O.SEED + 7)
        vals, ok = [], True
        for _ in range(40):
            M = P.SCM(G, mr)
            if M.prob(d) == 0:
                continue
            v = B.cert_value(D, kinds, M)
            ok &= v == M.prob(g + d) / M.prob(d)
            vals.append(v)
        assert ok, f'a certificate value differs from the conditional: {g} | {d}'
        if val == '0':
            assert all(v == 0 for v in vals)
        if val == '1':
            assert all(v == 1 for v in vals)
        spread = Counter('0' if v == 0 else '1' if v == 1 else '(0,1)' for v in vals)
        st[(val, why)] += 1
        groups[val].append((B.size(G, g, d), name, pa, bi, g, d, how, S, why,
                            dict(spread), len(vals)))
    for k in sorted(st):
        print(f'    value {k[0]}, by {k[1]}: {st[k]}')
    for val, title in (('0', 'trivial: 0 in every binary model'),
                       ('1', '1 in every binary model'),
                       ('a formula', 'non-trivial: a formula that depends on the model')):
        print(f'{title}: {len(groups[val])}')
        for x in sorted(groups[val], key=lambda x: x[0]):
            print('   ', x[1:7])
            print(f'        split on {x[7]}, {x[8]}; values in {x[10]} binary models: {x[9]}')
    print('every certificate value equals the direct conditional in every model tried')


if __name__ == '__main__':
    main()
