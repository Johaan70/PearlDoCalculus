r"""Unit X1 (docs/design-exclusion.md): the exclusion restriction against the graph.

Usage: python3 -I verification/exclusion_checks.py [--quick] [--summary FILE]
  --quick     at most 3 observed vertices
  --summary   append the result to FILE (GitHub's job summary)
  The recorded output is exclusion_checks_output.txt. Exit 1 on any disagreement.

The claim (Lean: Ctf.exclusion_tfae, Ctf/Exclusion.lean): for Z not in A, unit-level exclusion
Y_{z,a} = Y_{z',a} holds in every unit of every model on G exactly when every directed path
from Z to Y passes through A. Here Z, Y and A are observed, Y is not in A and Y is not Z,
and all values are binary.

  Path condition   by listing every directed path from Z to Y (no reachability search).
  Part A           every labelled DAG with at most 4 vertices, no latents. Exclusion is decided
                   by the definition: every unit (every response function of every vertex that
                   is not intervened on), every a. The search of part B runs too.
  Part B           every DAG with root latents and at most 4 observed vertices, up to renaming:
                   the observed edges go from lower to higher numbers, and the latents are a
                   family of child sets of size two or more, none inside another (a latent with
                   one child is part of that child's response function, and one whose child set
                   lies inside another's adds nothing to it). Exclusion is decided by a search
                   over pairs of worlds (0, a), (1, a): every value of every latent, shared by
                   the two worlds, then the observed vertices in order. A response function is
                   read at no more than two arguments, so a vertex whose arguments agree gets
                   one value and otherwise two free ones. The search reads no path. A pair it
                   finds is turned into response functions and evaluated again.
  Part C           the two corollaries, exactly (fractions), on the DAGs of part B without
                   latents: the noisy OR model (every kernel positive) has
                   P(Y=1 | do(1, 0)) != P(Y=1 | do(0, 0)) when a path avoids A; and when no
                   path does, P(y | do(z, a)) = P(y | do(a)) for every z, a in the noisy OR
                   model and in a random positive model. Rule 3's side condition, Y and Z
                   d-separated by A in G without the edges into A and Z (by moralization), is
                   compared with the path condition.
  Control          two wrong conditions, on part B, to see that the search can disagree:
                   "Z is not an ancestor of Y", and the criterion for an instrument, Z and Y
                   d-separated by A in G without the edges into A (moralization).
"""
import itertools
import random
import sys
import time
from fractions import Fraction

EPS = Fraction(1, 10)


# ---------------------------------------------------------------- graphs

def labelled_dags(n):
    """Parent sets of every labelled DAG on range(n), with a topological order."""
    arcs = [(u, v) for u in range(n) for v in range(n) if u != v]
    for k in range(2 ** len(arcs)):
        es = [e for i, e in enumerate(arcs) if k >> i & 1]
        order, left = [], set(range(n))
        while left:
            free = [v for v in left if not any(b == v and a in left for a, b in es)]
            if not free:
                break
            order.append(min(free))
            left.remove(min(free))
        if not left:
            yield {v: tuple(a for a, b in es if b == v) for v in range(n)}, order


def ordered_dags(n):
    arcs = list(itertools.combinations(range(n), 2))
    for k in range(2 ** len(arcs)):
        es = [e for i, e in enumerate(arcs) if k >> i & 1]
        yield {v: tuple(a for a, b in es if b == v) for v in range(n)}


def latent_families(n):
    """Antichains of subsets of range(n) of size at least two."""
    sets = [frozenset(c) for k in range(2, n + 1) for c in itertools.combinations(range(n), k)]

    def go(i, chosen):
        if i == len(sets):
            yield tuple(chosen)
            return
        yield from go(i + 1, chosen)
        if not any(s < sets[i] for s in chosen):
            yield from go(i + 1, chosen + [sets[i]])
    yield from go(0, [])


def with_latents(pa, fam, n):
    g = dict(pa)
    for i, cs in enumerate(fam):
        g[n + i] = ()
        for c in cs:
            g[c] = g[c] + (n + i,)
    return g


def queries(n):
    for Z in range(n):
        for Y in range(n):
            if Y != Z:
                rest = [v for v in range(n) if v not in (Z, Y)]
                for k in range(len(rest) + 1):
                    for A in itertools.combinations(rest, k):
                        yield Z, Y, frozenset(A)


# ---------------------------------------------------------------- the path condition

def paths(pa, Z, Y):
    if Z == Y:
        yield [Z]
        return
    for c in pa:
        if Z in pa[c]:
            for p in paths(pa, c, Y):
                yield [Z] + p


def path_cond(pa, Z, Y, A):
    return all(any(v in A for v in p) for p in paths(pa, Z, Y))


# ---------------------------------------------------------------- exclusion, exactly

def evaluate(pa, order, resp, interv):
    val = {}
    for v in order:
        val[v] = interv[v] if v in interv else resp[v][tuple(val[p] for p in pa[v])]
    return val


def excl_by_units(pa, order, Z, Y, A):
    """The definition: every unit, every a."""
    free = [v for v in order if v != Z and v not in A]
    tables = []
    for v in free:
        args = list(itertools.product((0, 1), repeat=len(pa[v])))
        tables.append([dict(zip(args, out))
                       for out in itertools.product((0, 1), repeat=len(args))])
    A = sorted(A)
    avals = [dict(zip(A, a)) for a in itertools.product((0, 1), repeat=len(A))]
    for fs in itertools.product(*tables):
        resp = dict(zip(free, fs))
        for a in avals:
            if (evaluate(pa, order, resp, {Z: 0, **a})[Y]
                    != evaluate(pa, order, resp, {Z: 1, **a})[Y]):
                return False
    return True


def find_worlds(pa, order, Z, Y, A):
    """A pair of worlds (0, a), (1, a) of one unit with different Y, or None. Vertices >= n
    with no parents (latents) come first in `order`; each gets one value for both worlds, as
    does any vertex whose arguments agree."""
    w0, w1 = {}, {}

    def go(i):
        if i == len(order):
            return w0[Y] != w1[Y]
        v = order[i]
        if v == Z:
            opts = ((0, 1),)
        elif v in A:
            opts = ((0, 0), (1, 1))
        elif all(w0[p] == w1[p] for p in pa[v]):
            opts = ((0, 0), (1, 1))
        else:
            opts = ((0, 0), (0, 1), (1, 0), (1, 1))
        for x, y in opts:
            w0[v], w1[v] = x, y
            if go(i + 1):
                return True
        return False
    return (dict(w0), dict(w1)) if go(0) else None


def confirm(pa, order, Z, Y, A, worlds):
    """The pair of worlds comes from a unit."""
    resp = {}
    for v in order:
        resp[v] = {args: 0 for args in itertools.product((0, 1), repeat=len(pa[v]))}
        for w in worlds:
            if v != Z and v not in A:
                resp[v][tuple(w[p] for p in pa[v])] = w[v]
    for z in (0, 1):
        w = worlds[z]
        if evaluate(pa, order, resp, {Z: z, **{v: w[v] for v in A}}) != w:
            return False
    return worlds[0][Y] != worlds[1][Y]


# ---------------------------------------------------------------- d-separation

def ancestors(pa, S):
    out, todo = set(S), list(S)
    while todo:
        for p in pa[todo.pop()]:
            if p not in out:
                out.add(p)
                todo.append(p)
    return out


def dsep(pa, x, y, S):
    """By moralization of the ancestral graph."""
    an = ancestors(pa, {x, y} | set(S))
    adj = {v: set() for v in an}
    for v in an:
        fam = [v, *pa[v]]
        for a in fam:
            adj[a].update(b for b in fam if b != a)
    seen, todo = {x}, [x]
    while todo:
        for b in adj[todo.pop()]:
            if b not in seen and b not in S:
                seen.add(b)
                todo.append(b)
    return y not in seen


def cut(pa, X):
    return {v: () if v in X else ps for v, ps in pa.items()}


# ---------------------------------------------------------------- laws under do (part C)

def do_law(pa, n, kernel, interv, Y):
    """P(Y = 1 | do(interv)); kernel[v][args] = P(v = 1 | args)."""
    tot = Fraction(0)
    for t in itertools.product((0, 1), repeat=n):
        if t[Y] != 1 or any(t[v] != b for v, b in interv.items()):
            continue
        w = Fraction(1)
        for v in range(n):
            if v not in interv:
                p = kernel[v][tuple(t[q] for q in pa[v])]
                w *= p if t[v] else 1 - p
        tot += w
    return tot


def or_kernel(pa):
    return {v: {args: (1 - EPS) * (1 if any(args) else 0) + EPS / 2
                for args in itertools.product((0, 1), repeat=len(pa[v]))} for v in pa}


def random_kernel(pa, rng):
    return {v: {args: Fraction(rng.randint(1, 9), 10)
                for args in itertools.product((0, 1), repeat=len(pa[v]))} for v in pa}


# ---------------------------------------------------------------- the checks

BAD = []


def bad(*what):
    BAD.append(what)
    if len(BAD) <= 10:
        print('DISAGREE', *what)


def part_a(nmax, out):
    for n in range(2, nmax + 1):
        t0, graphs, cases, yes = time.time(), 0, 0, 0
        for pa, order in labelled_dags(n):
            graphs += 1
            for Z, Y, A in queries(n):
                cases += 1
                c = path_cond(pa, Z, Y, A)
                yes += c
                e = excl_by_units(pa, order, Z, Y, A)
                s = find_worlds(pa, order, Z, Y, A) is None
                if not c == e == s:
                    bad('A', pa, Z, Y, A, c, e, s)
        out(f'  n={n}: {graphs} DAGs, {cases} cases (Z, A, Y); path condition and exclusion '
            f'hold in {yes}, both fail in {cases - yes}; {time.time() - t0:.0f} s')


def part_b(nmax, out):
    for n in range(2, nmax + 1):
        t0, graphs, cases, yes, w1, w2, w2a = time.time(), 0, 0, 0, 0, 0, 0
        fams = list(latent_families(n))
        for pa0 in ordered_dags(n):
            for fam in fams:
                graphs += 1
                pa = with_latents(pa0, fam, n)
                order = [n + i for i in range(len(fam))] + list(range(n))
                for Z, Y, A in queries(n):
                    cases += 1
                    c = path_cond(pa, Z, Y, A)
                    w = find_worlds(pa, order, Z, Y, A)
                    if c != (w is None):
                        bad('B', pa, Z, Y, A, c, w)
                    if w is None:
                        yes += 1
                    elif not confirm(pa, order, Z, Y, A, w):
                        bad('B, not a unit', pa, Z, Y, A, w)
                    w1 += (Z not in ancestors(pa, {Y})) != (w is None)
                    if dsep(cut(pa, A), Z, Y, A) != (w is None):
                        w2 += 1
                        w2a += w is None
        out(f'  n={n}: {graphs} latent DAGs ({len(fams)} families of latents), {cases} cases; '
            f'both hold in {yes}, both fail in {cases - yes}; {time.time() - t0:.0f} s')
        out(f'       control: "not an ancestor" is wrong in {w1} cases; the instrument '
            f'criterion differs in {w2}, in {w2a} of them exclusion holds')
        if n >= 3 and (w1 == 0 or w2 == 0 or w2 != w2a):
            bad('control', n, w1, w2, w2a)


def part_c(nmax, out):
    rng = random.Random(20261210)
    for n in range(2, nmax + 1):
        t0, graphs, cases, yes = time.time(), 0, 0, 0
        for pa in ordered_dags(n):
            graphs += 1
            kor, krnd = or_kernel(pa), random_kernel(pa, rng)
            for Z, Y, A in queries(n):
                cases += 1
                c = path_cond(pa, Z, Y, A)
                yes += c
                if dsep(cut(pa, A | {Z}), Y, Z, A) != c:
                    bad('C, rule 3', pa, Z, Y, A, c)
                if not c:
                    a0 = {v: 0 for v in A}
                    if (do_law(pa, n, kor, {Z: 0, **a0}, Y)
                            == do_law(pa, n, kor, {Z: 1, **a0}, Y)):
                        bad('C, OR model', pa, Z, Y, A)
                else:
                    for k in (kor, krnd):
                        for a in itertools.product((0, 1), repeat=len(A)):
                            av = dict(zip(sorted(A), a))
                            laws = {do_law(pa, n, k, {Z: z, **av}, Y) for z in (0, 1)}
                            laws.add(do_law(pa, n, k, av, Y))
                            if len(laws) != 1:
                                bad('C, effect', pa, Z, Y, A, av)
        out(f'  n={n}: {graphs} DAGs, {cases} cases: in {cases - yes} the OR model has two '
            f'different effects, in {yes} the effects are equal in two models; rule 3 agrees '
            f'in all; {time.time() - t0:.0f} s')


def main():
    nmax = 3 if '--quick' in sys.argv else 4
    lines = []

    def out(s):
        print(s, flush=True)
        lines.append(s)
    t0 = time.time()
    out('Unit X1: the path condition against exclusion, binary values')
    out('Part A: labelled DAGs, every unit')
    part_a(nmax, out)
    out('Part B: DAGs with root latents, up to renaming')
    part_b(nmax, out)
    out('Part C: laws under do, and rule 3')
    part_c(nmax, out)
    out(f'{len(BAD)} disagreements; {time.time() - t0:.0f} s')
    out('EXCLUSION CHECK OK' if not BAD else 'EXCLUSION CHECK FAILED')
    if '--summary' in sys.argv:
        with open(sys.argv[sys.argv.index('--summary') + 1], 'a') as f:
            f.write('### Exclusion restriction (unit X1)\n\n```\n' + '\n'.join(lines) + '\n```\n')
    sys.exit(1 if BAD else 0)


if __name__ == '__main__':
    main()
