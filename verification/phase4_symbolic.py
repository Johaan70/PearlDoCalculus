"""Phase 4, unit M5: a prototype of the symbolic counterfactual check (docs/design-phase4.md,
item 4 and "Identifiability, with symbolic values"), compared with the concrete ctfID of
verification/phase4_checks.py on random ADMGs, models and queries.

The symbolic check: minimize each event; drop the events whose variable is intervened on
(value 0 on a label conflict); add the ancestors in G_{X-bar}, each with a fresh label;
form the ctf-factor atoms W_{pa} = w; unify labels where two atoms have the same vertex
and parent labels (a fresh label takes the other one, two constants give the value 0);
then check, per c-component, that every vertex in a subscript has one label, and that
this is its own label if the vertex is in the component (CLB21 Def. 6).

Interpretations are injective, and fresh labels range over every value. Identifying
labels keeps the check passing or makes the term 0, so the generic term decides. The
concrete check enumerates binary values only, so it can pass where the symbolic check
fails: a fresh label that would need a third value. Expected: every disagreement is
('ok', 'fail'), and none is ('fail', 'ok').

Run: python3 verification/phase4_symbolic.py [iterations] [seed]
"""
import itertools
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from phase4_checks import Fail, SCM, ctfid, minimize, random_admg, random_event  # noqa: E402


def S_(d):
    return tuple(sorted(d.items()))


def sym_check(G, q):
    """q: list of (v, {vertex: label}, label); labels are tuples ('c', ...) for constants.
    Returns 'zero', 'fail' or 'ok'."""
    atoms = []
    for (v, sub, lab) in q:
        sub = dict(minimize(G, v, S_(sub)))
        if v in sub:
            if sub[v] != lab:
                return 'zero'
            continue
        atoms.append((v, S_(sub), lab))
    var, order = {}, []
    for (v, t, lab) in atoms:
        if (v, t) not in var:
            var[(v, t)] = []
            order.append((v, t))
        var[(v, t)].append(lab)
    fresh = itertools.count()
    i = 0
    while i < len(order):
        (W, t) = order[i]
        i += 1
        td = dict(t)
        for P in G.pa[W]:
            if P in td:
                continue
            k = (P, minimize(G, P, t))
            if k not in var:
                var[k] = [('f', P, next(fresh))]
                order.append(k)
    factors = []
    for (W, t) in order:
        td = dict(t)
        pl = tuple((P, td[P] if P in td else var[(P, minimize(G, P, t))][0]) for P in G.pa[W])
        for lab in var[(W, t)]:
            factors.append((W, pl, lab))
    sigma = {}

    def f(lab):
        while lab in sigma:
            lab = sigma[lab]
        return lab

    changed = True
    while changed:
        changed = False
        seen = {}
        for (W, pl, lab) in factors:
            key = (W, tuple((P, f(x)) for P, x in pl))
            lv = f(lab)
            if key in seen and seen[key] != lv:
                a, b = seen[key], lv
                if a[0] == 'c' and b[0] == 'c':
                    return 'zero'
                if a[0] == 'f':
                    sigma[a] = b
                else:
                    sigma[b] = a
                changed = True
                break
            seen[key] = lv
    verts = sorted(set(W for (W, _, _) in factors))
    par = {v: v for v in verts}

    def find(x):
        while par[x] != x:
            x = par[x]
        return x

    for (a, b) in G.bi:
        if a in par and b in par:
            par[find(b)] = find(a)
    for c in set(find(v) for v in verts):
        labs, insub = {}, set()
        for (W, pl, lab) in factors:
            if find(W) != c:
                continue
            labs.setdefault(W, set()).add(f(lab))
            for P, x in pl:
                labs.setdefault(P, set()).add(f(x))
                insub.add(P)
        if any(len(labs[P]) > 1 for P in insub):
            return 'fail'
    return 'ok'


def main():
    iters = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 11)
    agree, kinds, ex = 0, {}, []
    for _ in range(iters):
        G = random_admg(rng, rng.randint(3, 4))
        M = SCM(G, rng)
        for _ in range(6):
            gamma = sorted(set(random_event(rng, G) for _ in range(rng.randint(1, 3))))
            try:
                ctfid(G, gamma, M)
                conc = 'ok'
            except Fail:
                conc = 'fail'
            q = [(v, {u: ('c', u, x) for u, x in sub}, ('c', v, x)) for (v, sub, x) in gamma]
            s = sym_check(G, q)
            if (s != 'fail') == (conc == 'ok'):
                agree += 1
            else:
                kinds[(conc, s)] = kinds.get((conc, s), 0) + 1
                if len(ex) < 3:
                    ex.append((G.pa, G.bi, gamma))
    print('agree', agree, 'disagree', sum(kinds.values()), kinds)
    for e in ex:
        print('  example: parents', e[0], 'bidirected', e[1], 'query', e[2])
    print('OK' if ('fail', 'ok') not in kinds and ('fail', 'zero') not in kinds else 'UNSOUND')


if __name__ == '__main__':
    main()
