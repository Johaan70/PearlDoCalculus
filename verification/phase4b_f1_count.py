r"""Phase 4b, unit F1 (docs/design-phase4b.md, section "F1"): the size of B10's search on five
observed vertices, counted exactly, with no query decided.

Usage:
  python3 -I verification/phase4b_f1_count.py verification [--brute K]
      Counts, for four and for five observed vertices: the ADMGs up to renaming, the units, and
      the queries of each of B10's forms (docs/design-phase4b.md, section "B10"), with B10's
      limits: labels 0 and 1, at most two vertices in a subscript, subscripts minimized
      (Correa et al., Lemma 2), queries counted up to swapping the two labels at vertices, as
      `phase4b_four.least` keeps them. --brute K: also count the queries of parts A and A4 of
      K four-vertex graphs by `phase4b_four`'s own loops (default 12), and of every four-vertex
      graph's events by `phase4b_four.events`, and compare.

Method [checked against phase4b_four on four vertices, below]:
* Graphs. One ADMG per class, as `phase4b_four.graphs` picks it: the directed part is the least
  of its renamings that keep 0..n-1 a topological order (a DAG class), and the bidirected part
  the least of its images under that DAG's automorphisms. So the classes are the DAG classes
  times the orbits of bidirected edge sets under each DAG's automorphism group.
* Events. An event is (v, s, x); `minimize` keeps X ∩ An_{G_X̄}(v) of a subscript on X, which
  depends on the directed edges only. With K(v, X) that kept set, the events at v are the
  labellings of the distinct K(v, X), |X| <= 2, times the label x. So every count below depends
  on the DAG only, and is the same for all bidirected parts.
* Queries. A query (gamma, delta) is a pair of disjoint sets of events with given sizes; the
  flips (a set f of vertices whose labels are swapped) act on them, and B10 keeps one query per
  orbit (`least`). By Burnside's lemma the orbits are the mean over the 2^n flips of the pairs
  that the flip fixes. A flip fixes an event iff it flips none of the event's vertices
  (v and the subscript's); the others it pairs off. A pair (gamma, delta) is fixed iff both are
  unions of those orbits.
* Units. A unit is a graph and an event whose labels are all 0 (`phase4b_four.zero`): one at v
  for each distinct K(v, X).
* Forms (|gamma|, |delta|): part A = (1, 1), (1, 2), (2, 1); part A4 = (1, 3); part B samples
  queries of four or five events: "other" (1, 3) and (2, 2), "linked" (1, 2), (1, 3), (1, 4)
  (gamma one event, delta two to four), so its population is A4's form, (2, 2) and (1, 4).
"""
import itertools
import os
import sys
import time
from collections import Counter
from math import comb

sys.path.insert(0, os.path.abspath(sys.argv[1]))

FORMS = [('A', 1, 1), ('A', 1, 2), ('A', 2, 1), ('A4', 1, 3), ('B', 2, 2), ('B', 1, 4)]


def dag_classes(n):
    """{canonical directed edge tuple: its automorphisms}; canonical as in phase4b_four.graphs."""
    pairs = list(itertools.combinations(range(n), 2))
    perms = list(itertools.permutations(range(n)))
    out = {}
    for m in range(1 << len(pairs)):
        de = [e for i, e in enumerate(pairs) if m >> i & 1]
        ok = [p for p in perms if all(p[a] < p[b] for a, b in de)]
        c = min(tuple(sorted((p[a], p[b]) for a, b in de)) for p in ok)
        if c == tuple(de) and c not in out:
            out[c] = [p for p in ok if tuple(sorted((p[a], p[b]) for a, b in de)) == c]
    return out


def bidirected_reps(n, aut):
    """The least image of each orbit of bidirected edge sets under the automorphisms."""
    pairs = list(itertools.combinations(range(n), 2))
    reps = set()
    for m in range(1 << len(pairs)):
        be = [e for i, e in enumerate(pairs) if m >> i & 1]
        reps.add(min(tuple(sorted(tuple(sorted((p[a], p[b]))) for a, b in be)) for p in aut))
    return sorted(reps)


def kept(pa, v, X):
    """minimize's kept set: X ∩ An_{G_X̄}(v) (phase4_checks.minimize)."""
    seen, stack = {v}, [v]
    while stack:
        w = stack.pop()
        if w in X:
            continue
        for p in pa[w]:
            if p not in seen:
                seen.add(p)
                stack.append(p)
    return frozenset(X) & seen


def supports(n, de):
    """For each vertex v, the distinct kept sets K(v, X), |X| <= 2."""
    pa = [[a for a, b in de if b == v] for v in range(n)]
    out = []
    for v in range(n):
        others = [u for u in range(n) if u != v]
        out.append(sorted({kept(pa, v, X) for k in range(3) for X in itertools.combinations(others, k)},
                          key=sorted))
    return out


def fixed_pairs(F, T, a, b):
    """Pairs (gamma, delta), disjoint, |gamma| = a, |delta| = b, unions of F fixed events and
    T pairs of swapped events."""
    tot = 0
    for i in range(a + 1):
        if (a - i) % 2:
            continue
        for j in range(b + 1):
            if (b - j) % 2:
                continue
            p, q = (a - i) // 2, (b - j) // 2
            if i + j > F or p + q > T:
                continue
            tot += comb(F, i) * comb(F - i, j) * comb(T, p) * comb(T - p, q)
    return tot


def counts(n, de, avoid=frozenset()):
    """(events, units, {form: queries}) on one graph with directed edges de; with avoid, only
    the queries with no event at a vertex of avoid (a set of sinks: no subscript holds one)."""
    sup = [[] if v in avoid else Ks for v, Ks in enumerate(supports(n, de))]
    E = sum(2 * 2 ** len(K) for Ks in sup for K in Ks)
    units = sum(len(Ks) for Ks in sup)
    out = {}
    for _, a, b in FORMS:
        tot = 0
        for f in range(1 << n):
            Fx = sum(2 * 2 ** len(K) for v in range(n) for K in sup[v]
                     if not (f >> v & 1) and not any(f >> u & 1 for u in K))
            tot += fixed_pairs(Fx, (E - Fx) // 2, a, b)
        assert tot % (1 << n) == 0
        out[(a, b)] = tot >> n
    return E, units, out


def sinks(n, de):
    return [v for v in range(n) if not any(a == v for a, _ in de)]


def total_order(n, de):
    """The DAG has a directed path through all its vertices (so one topological order, and
    in its canonical form that path is 0 -> 1 -> ... -> n-1)."""
    return all((i, i + 1) in de for i in range(n - 1))


def irreducible(n, de):
    """{form: queries with an event at every sink}, by inclusion and exclusion over the sinks
    left out. Every vertex is an ancestor of a sink, and a sink of no other vertex, so these are
    the queries whose events' ancestors are all n vertices; any other query only involves the
    ancestors of its events, a graph on fewer vertices [argued]."""
    out = Counter()
    sk = sinks(n, de)
    for r in range(len(sk) + 1):
        for S in itertools.combinations(sk, r):
            for k, v in counts(n, de, frozenset(S))[2].items():
                out[k] += (-1) ** r * v
    return out


def survey(n):
    t0 = time.time()
    dags = dag_classes(n)
    graphs, units, q, perg = 0, 0, Counter(), []
    by_edges = Counter()
    for de, aut in sorted(dags.items()):
        nb = len(bidirected_reps(n, aut))
        E, u, c = counts(n, de)
        irr = irreducible(n, de)
        tot = total_order(n, de)
        graphs += nb
        units += nb * u
        for k, v in c.items():
            q[k] += nb * v
            q[('irreducible',) + k] += nb * irr[k]
            if tot:
                q[('total order',) + k] += nb * v
                q[('total order, irreducible',) + k] += nb * irr[k]
        q['total order graphs'] += nb * tot
        perg.append((E, u, c, nb, len(de)))
        by_edges[len(de)] += nb
    return dict(dags=len(dags), graphs=graphs, units=units, q=q, perg=perg, by_edges=by_edges,
                seconds=round(time.time() - t0, 1))


def burnside_graphs(n):
    """The ADMG classes counted independently, by Burnside's lemma over all renamings: a renaming
    fixes a labelled ADMG iff it fixes its DAG and its bidirected part; the latter are 2 to the
    number of its cycles on unordered pairs."""
    pairs = list(itertools.combinations(range(n), 2))
    dags = []
    for o in itertools.product((0, 1, 2), repeat=len(pairs)):
        E = [(a, b) if c == 1 else (b, a) for (a, b), c in zip(pairs, o) if c]
        pa = [[a for a, b in E if b == v] for v in range(n)]
        done, left = set(), set(range(n))
        while left:  # Kahn: acyclic iff every vertex is removed
            free = [v for v in left if set(pa[v]) <= done]
            if not free:
                break
            done |= set(free)
            left -= set(free)
        if not left:
            dags.append(frozenset(E))
    tot = 0
    for p in itertools.permutations(range(n)):
        fixed = sum(frozenset((p[a], p[b]) for a, b in E) == E for E in dags)
        cyc, seen = 0, set()
        for e in pairs:
            if e not in seen:
                cyc += 1
                while e not in seen:
                    seen.add(e)
                    e = tuple(sorted((p[e[0]], p[e[1]])))
        tot += fixed * 2 ** cyc
    return len(dags), tot // len(list(itertools.permutations(range(n))))


def part(c, name):
    return sum(c[(a, b)] for f, a, b in FORMS if f == name)


def brute(k):
    """phase4b_four's own loops on k four-vertex graphs, against the counts above."""
    import phase4b_four as B
    GS = B.graphs()
    step = max(1, len(GS) // k)
    bad = 0
    for pa, bi in GS[::step][:k]:
        D = B.P.ADMG(4, [list(p) for p in pa], bi)
        ev = B.events(D)
        de = tuple(sorted((p, v) for v in range(4) for p in pa[v]))
        E, u, c = counts(4, de)
        na = n4 = 0
        for i, e in enumerate(ev):
            if not B.zero(e):
                continue
            rest = [x for x in ev if x != e]
            qa = itertools.chain((([e], list(d)) for j in (1, 2) for d in itertools.combinations(rest, j)),
                                 (([e, f], [x]) for f in ev[i + 1:] for x in rest if x != f))
            na += sum(B.least(g, d) for g, d in qa)
            n4 += sum(B.least([e], list(d)) for d in itertools.combinations(rest, 3))
        want = (len(ev), sum(B.zero(e) for e in ev), na, n4)
        got = (E, u, part(c, 'A'), c[(1, 3)])
        bad += want != got
        print(f'  brute {pa} {bi}: events, units, A, A4 = {want}; counted {got}'
              + ('' if want == got else '  MISMATCH'))
    # events of every four-vertex graph
    for pa, bi in GS:
        D = B.P.ADMG(4, [list(p) for p in pa], bi)
        de = tuple(sorted((p, v) for v in range(4) for p in pa[v]))
        ev = B.events(D)
        E, u, _ = counts(4, de)
        bad += (len(ev), sum(B.zero(e) for e in ev)) != (E, u)
    reps = []
    for de, aut in sorted(dag_classes(4).items()):
        reps += [(tuple(tuple(a for a, b in de if b == v) for v in range(4)), list(be))
                 for be in bidirected_reps(4, aut)]
    same = sorted((pa, tuple(bi)) for pa, bi in reps) == sorted((pa, tuple(bi)) for pa, bi in GS)
    print(f'  every four-vertex graph: events and units as phase4b_four.events: '
          f'{"yes" if not bad else "NO"}; the same {len(GS)} representatives as phase4b_four.graphs: '
          f'{"yes" if same else "NO"}')
    return bad == 0 and same


def main():
    args = sys.argv[2:]
    k = int(args[args.index('--brute') + 1]) if '--brute' in args else 12
    ok = True
    res = {}
    for n in (4, 5):
        s = survey(n)
        res[n] = s
        q = s['q']
        print(f'--- {n} observed vertices ({s["seconds"]} s)')
        print(f'DAG classes: {s["dags"]}; ADMG classes (graphs): {s["graphs"]}; units: {s["units"]}')
        print('graphs by number of directed edges: ' +
              ', '.join(f'{e}: {c}' for e, c in sorted(s['by_edges'].items())))
        for name, a, b in FORMS:
            print(f'  form |gamma| = {a}, |delta| = {b} (part {name}): {q[(a, b)]:,} queries')
        print(f'  part A (all three forms): {part(q, "A"):,}; part A4: {q[(1, 3)]:,}; '
              f'four and five events (part B population): {q[(1, 3)] + q[(2, 2)] + q[(1, 4)]:,}')
        print(f'  graphs with a directed path through all {n} vertices ("total order"): '
              f'{q["total order graphs"]}')
        print('  irreducible queries (an event at every sink), all graphs | total order, all | '
              'total order, irreducible:')
        for name, a, b in FORMS:
            print(f'    ({a}, {b}) part {name}: {q[("irreducible", a, b)]:,} | '
                  f'{q[("total order", a, b)]:,} | {q[("total order, irreducible", a, b)]:,}')
        Es = sorted(E for E, u, c, nb, ne in s['perg'] for _ in range(nb))
        print(f'  events per graph: min {Es[0]}, median {Es[len(Es) // 2]}, max {Es[-1]}')
        for name, key in (('A', None), ('A4', (1, 3))):
            per = sorted(v for E, u, c, nb, _ in s['perg']
                         for v in [part(c, 'A') if key is None else c[key]] for _ in range(nb))
            print(f'  part {name} queries per graph: min {per[0]:,}, median {per[len(per) // 2]:,}, '
                  f'max {per[-1]:,}, mean {sum(per) / len(per):,.0f}')
        print('  by number of directed edges: edges, graphs, units, part A, part A4')
        rows = Counter()
        for E, u, c, nb, ne in s['perg']:
            rows[(ne, 'g')] += nb
            rows[(ne, 'u')] += nb * u
            rows[(ne, 'A')] += nb * part(c, 'A')
            rows[(ne, 'A4')] += nb * c[(1, 3)]
        for ne in sorted({ne for ne, _ in rows}):
            print(f'    {ne}: {rows[(ne, "g")]}, {rows[(ne, "u")]}, {rows[(ne, "A")]:,}, '
                  f'{rows[(ne, "A4")]:,}')
    for n in (4, 5):
        nd, ng = burnside_graphs(n)
        print(f'check, {n} vertices, by Burnside over all renamings: {nd} labelled DAGs, {ng} ADMG '
              f'classes, against {res[n]["graphs"]}: {"ok" if ng == res[n]["graphs"] else "WRONG"}')
        ok = ok and ng == res[n]['graphs']
    # checks against B10's records on four vertices (docs/design-phase4b.md, section "B10")
    q4 = res[4]['q']
    for what, got, want in (('graphs', res[4]['graphs'], 1567), ('units', res[4]['units'], 16056),
                            ('part A queries (runs #3 and #6)', part(q4, 'A'), 12031508)):
        print(f'check, four vertices, {what}: {got} against {want}: {"ok" if got == want else "WRONG"}')
        ok = ok and got == want
    print('check, brute force with phase4b_four on four vertices:')
    ok = brute(k) and ok
    print('F1 COUNT OK' if ok else 'F1 COUNT FAILED')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
