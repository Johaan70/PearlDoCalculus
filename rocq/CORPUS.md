# The corpus format (unit R1; format version 2, unit R7)

The corpus is a set of test cases that the Lean side exports as Rocq source, and that the
Rocq checker (units R7–R8) evaluates with the Rocq definitions of units R2–R6. Each case
states an expected answer; the checker computes its own answer and reports, for every
case, whether the two agree. This file fixes the format: plain data built from natural
numbers, Booleans, lists, pairs, and one inductive type for formulas. It does not depend
on the Lean or the Rocq definitions.

## 1. Conventions

* **Numbers** are natural numbers (`nat`).
* **Vertices** of a graph with `n` vertices are the numbers `0, ..., n − 1`.
* **A vertex set** is a list of vertices in strictly increasing order (so no repetitions).
  The empty list is the empty set.
* **Values**: a vertex `v` with cardinality `card(v) ≥ 1` takes the values
  `0, ..., card(v) − 1`.
* **A rational** is a pair `(num, den)` of natural numbers with `den ≥ 1`, standing for
  `num / den`. It need not be in lowest terms. Every rational in the corpus is therefore
  nonnegative; the only constant in formulas is `1`.
* **Mixed-radix index.** For vertices `p_1 < p_2 < ... < p_k` with values
  `a_1, ..., a_k`, the index of the assignment is
  `idx = (...((a_1 · c_2 + a_2) · c_3 + a_3) ...) · c_k + a_k`, where `c_j = card(p_j)`:
  the last vertex varies fastest. For `k = 0` the index is `0`.
* **Case numbers**: in each of the three case lists, the case at position `i` (counting
  from 0) has number `i`. Its number is also its first field, and the checker reports a
  case whose number field differs from its position as malformed.

## 2. Graphs

A graph is a triple `(n, edges, latent)`:

| field | type | meaning |
|---|---|---|
| `n` | `nat` | the number of vertices, `n ≥ 1` |
| `edges` | list of `(nat, nat)` | the directed edges: `(a, b)` is the edge `a → b` |
| `latent` | vertex set | the latent vertices; all others are observed |

Well-formedness:

* every edge `(a, b)` has `a < n`, `b < n`, `a ≠ b`;
* `edges` is in strictly increasing lexicographic order (so there are no duplicate edges);
* the directed graph has no directed cycle;
* every latent vertex is `< n`, and **no latent vertex has a parent**: there is no edge
  `(a, b)` with `b` latent.

The latent vertices are the background variables U of SP08 Def. 1 (p. 1943); the observed
vertices are its V. A latent vertex with two or more children stands for the bidirected
arcs between each pair of its children. The **mixed graph of a graph** (used by the ID
cases) has the observed vertices; a directed edge `a → b` for each edge `(a, b)` between
observed vertices; and a bidirected edge `a ↔ b` for each pair of distinct observed
vertices with a common latent parent. Since latent vertices have no parents, this is the
latent projection of RERS Def. A.2 (Suppl. p. 3).

## 3. d-separation cases

A d-separation case is `(id, g, X, Y, Z, expected)`:

| field | type | meaning |
|---|---|---|
| `id` | `nat` | the case number |
| `g` | graph | the graph |
| `X`, `Y`, `Z` | vertex sets | pairwise disjoint sets of vertices of `g` (latent or observed) |
| `expected` | `bool` | the expected answer |

`expected` is `true` exactly when `X` and `Y` are d-separated by `Z` in the directed graph
`g`, with all its vertices (the latent marks play no role here), in the sense of Pearl09
Def. 1 (p. 106) on simple paths: every path between a vertex of `X` and a vertex of `Y`
is blocked by `Z`. When `X` or `Y` is empty, the answer is `true`.

## 4. ID cases

An ID case is `(id, g, X, Y, expected)`:

| field | type | meaning |
|---|---|---|
| `id` | `nat` | the case number |
| `g` | graph | the graph |
| `X` | vertex set | observed vertices, the intervention set; may be empty |
| `Y` | vertex set | observed vertices, the outcome set; nonempty, disjoint from `X` |
| `expected` | `bool` | the expected answer |

`expected` is `true` exactly when the ID algorithm of SP08 Fig. 4 (p. 1952), run on the
mixed graph of `g` (section 2) with the sets `Y` and `X`, returns an expression, and
`false` when it fails (line 5). By SP08 Theorems 18 and 38 this is the same as
P(y | do(x)) being identifiable in `g`.

## 5. Formula cases

### 5.1 Formulas

A formula is a term of the following grammar (the names in the second column are the
constructor names of the Rocq rendering, section 6):

| formula | constructor | meaning |
|---|---|---|
| the number 1 | `fOne` | 1 |
| P(Ys \| Zs, do(Xs)) | `fP Ys Zs Xs` | a probability term; `Ys`, `Zs`, `Xs` are vertex sets |
| a · b | `fMul a b` | product |
| a / b | `fDiv a b` | quotient |
| ∑_{Vs} a | `fSum Vs a` | sum over all values of the vertices in the vertex set `Vs` |

In `fP Ys Zs Xs` the three sets are pairwise disjoint sets of observed vertices; `Zs` (no
conditioning) and `Xs` (no intervention) may be empty, and so may `Ys`. In `fSum Vs a`
the set `Vs` is a set of observed vertices; it may be empty.

### 5.2 Models

A model of a graph `g` (SP08 Def. 1, with finite value sets and rational parameters) is a
triple `(card, laws, tables)`:

| field | type | meaning |
|---|---|---|
| `card` | list of `nat` | `card(v)` for every vertex `v = 0, ..., n − 1`, in that order; each `≥ 1` |
| `laws` | list of lists of rationals | one law per latent vertex, in increasing order of the vertex |
| `tables` | list of lists of `nat` | one function table per observed vertex, in increasing order of the vertex |

* The law of a latent vertex `l` is a list of `card(l)` rationals: the probability of each
  value `0, ..., card(l) − 1`. The rationals sum to exactly 1.
* The table of an observed vertex `v` with parents `p_1 < ... < p_k` in `g` (latent and
  observed parents alike) is a list of length `card(p_1) · ... · card(p_k)` (length 1 if
  `v` has no parent) with entries `< card(v)`. The function of `v` maps parent values
  `a_1, ..., a_k` to the entry at their mixed-radix index (section 1).

All randomness comes from the latent vertices; a private error term of an observed vertex
is a latent vertex with that single child.

**Semantics** (SP08 pp. 1943–1944; Pearl09 eq. (7), p. 108):

* A background assignment `u` gives a value to every latent vertex; its probability is
  `P(u) = ∏_l law_l(u_l)`.
* For a set `X` of observed vertices with values `x`, the solution of the submodel `M_x`
  at `u` gives every latent vertex its value in `u`, every vertex of `X` its value in `x`,
  and every other observed vertex the value of its function at the values of its parents
  (computed along any topological order; the result is unique because `g` is acyclic).
* For a set `W` of observed vertices with values `w`,
  `P_x(w) = ∑_{u : the solution of M_x at u agrees with w on W} P(u)` (SP08 p. 1944).
  With `X` empty this is the observed law `P(w)`. For `W` empty it is 1.
* A model is **positive** when `P(v) > 0` for every assignment `v` of values to all
  observed vertices.

### 5.3 Evaluation of a formula

A formula is evaluated in a model at an **environment** σ, a partial assignment of values
to observed vertices:

* `fOne` ↦ 1;
* `fP Ys Zs Xs` ↦ `P_{σ(Xs)}(σ(Ys), σ(Zs)) / P_{σ(Xs)}(σ(Zs))`, where `σ(S)` is the
  restriction of σ to `S`, and the first probability is that of the values of
  `Ys ∪ Zs`;
* `fMul a b` ↦ the product of the values of `a` and `b`;
* `fDiv a b` ↦ the value of `a` divided by the value of `b`;
* `fSum Vs a` ↦ the sum, over all assignments `s` of values to `Vs`, of the value of `a`
  at the environment σ updated by `s` (the values in `s` replace those in σ on `Vs`; an
  inner `fSum` may thus rebind a vertex bound outside it).

Division by zero gives 0 (`q / 0 = 0`, in both `fP` and `fDiv`). Arithmetic is exact
(rational). A vertex is **free** in a formula when it occurs in an `fP` term and no
enclosing `fSum` binds it (unit R8; this replaces "closed for", see "Changes"). An
environment for a formula gives a value to each of its free vertices.

A **zero denominator** is met when the evaluation divides by 0: in an `fP` term whose
`P_{σ(Xs)}(σ(Zs))` is 0, or in an `fDiv` whose second argument has the value 0, at any
environment reached (inside an `fSum`, at any of its assignments). In a positive model no
zero denominator is ever met (every `P_x(w)` is then positive, and so is every value of a
formula), so a zero denominator signals a model that is not positive.

### 5.4 The case

A formula case is `(id, g, X, Y, f, models, expected)`:

| field | type | meaning |
|---|---|---|
| `id` | `nat` | the case number |
| `g` | graph | the graph |
| `X` | vertex set | observed vertices, the intervention set; may be empty |
| `Y` | vertex set | observed vertices, the outcome set; nonempty, disjoint from `X` |
| `f` | formula | the formula; its free vertices are observed, and may lie outside `X ∪ Y` |
| `models` | list of models | nonempty; every model is a model of `g` and positive |
| `expected` | `bool` | the expected answer |

Let `W` be the set of free vertices of `f` that are not in `X ∪ Y`. `expected` is `true`
exactly when, for every model in `models`, all values `x` of `X`, `y` of `Y` and `w` of
`W`, the value of `f` at the environment `(x, y, w)` equals `P_x(y)` in that model. This is
the stronger reading: the equality must hold at every `w`, not at one chosen `w`. (For
example the napkin formula, with `W = {W2}`.)

The checker evaluates a well-formed formula case in every model, and reports it as
**zero denominator** when a zero denominator is met in any model, at any of these
environments, whatever the values; otherwise as **malformed** when a model is not
positive; otherwise as `agree` or `disagree`. A case with a zero denominator never
passes, not even as a control.

**Details.** For every well-formed formula case that disagrees or meets a zero
denominator, the checker prints one entry (`formula_details`, in case order):

```
(case number, model index, [:: values of X, then of Y, then of W], (num, den), (num, den))
```

The values of each of `X`, `Y` and `W` are listed in increasing order of the vertex; the
first pair is the value of `f`, the second `P_x(y)`, both in lowest terms. The
environment is the first one, in the order of the models and then of the values (`x`,
then `y`, then `w`, each in mixed-radix order), at which a zero denominator is met or the
two values differ; for a control that agrees everywhere, it is the first environment of
the first model. All numbers of an entry are printed as integers (Rocq's `Z`, with
`Z_scope` open), so that they appear as plain numbers.

## 6. The file (Rocq rendering)

The Lean side writes one Rocq source file, `CorpusData.v` (not committed; `rocq/corpus_check.sh`
compiles it as `PearlCorpus.CorpusData`, then `rocq/corpus/Run.v`). It uses the
types of the corpus format, which unit R7 defines in `rocq/theories/CorpusFormat.v` with
exactly these shapes (a tuple `(a, b, c)` is `((a, b), c)` in Rocq):

| name | Rocq type |
|---|---|
| vertex set | `seq nat` |
| graph | `nat * seq (nat * nat) * seq nat` |
| d-separation case | `nat * graph * seq nat * seq nat * seq nat * bool` |
| ID case | `nat * graph * seq nat * seq nat * bool` |
| rational | `nat * nat` |
| model | `seq nat * seq (seq (nat * nat)) * seq (seq nat)` |
| formula | the inductive type with constructors `fOne`, `fP`, `fMul`, `fDiv`, `fSum` of section 5.1, arguments in that order |
| formula case | `nat * graph * seq nat * seq nat * formula * seq model * bool` |

Lists are written with MathComp's notation `[:: a; b; c]` (and `[::]` for the empty list),
Booleans as `true` and `false`, numbers in decimal. The file contains, in this order:

1. `From PearlRocq Require Import CorpusFormat.` (and the MathComp imports it needs);
2. `Definition corpus_version : nat := 2.`
3. `Definition corpus_counts : nat * nat * nat := (Nd, Ni, Nf).` — the number of
   d-separation, ID and formula cases;
4. `Definition corpus_controls : seq (nat * nat) := [:: ...].` — the negative controls,
   as pairs `(kind, number)` with kind `0` for a d-separation case, `1` for an ID case
   and `2` for a formula case, in increasing lexicographic order, without repetitions. A
   control is a well-formed case whose `expected` is deliberately wrong;
5. the chunks: `Definition dsep_chunk_0 : seq dsep_case := [:: ...].`,
   `dsep_chunk_1`, ..., each with at most 100 cases, in case order; likewise
   `id_chunk_k` and `formula_chunk_k`;
6. `Definition dsep_cases : seq dsep_case := dsep_chunk_0 ++ dsep_chunk_1 ++ ... .`
   (or `[::]` with no case), and likewise `id_cases` and `formula_cases`.

Rocq comments `(* ... *)` may appear anywhere (for instance the names of the vertices of a
graph from a paper); the checker ignores them. Rocq's `nat` is unary, so the exporter
keeps numbers small: every numerator and denominator at most 1000, at most 3000 cases in
each list, graphs of at most 12 vertices (`n ≤ 12`; the checker reports a larger graph as
malformed).

The checker reports, for every case, `agree` when the case is well-formed (every condition
above, its number field included) and its computed answer equals `expected`, and
`disagree`, `malformed` or (for a formula case, section 5.4) `zero denominator`
otherwise. The corpus passes when the version is 2, the counts
equal the lengths of the lists, every case is well-formed, and the cases that disagree
are exactly the controls. A malformed case never passes, not even as a control.

## 7. Examples

The bow arc graph of SP08 Fig. 1 (a) (p. 1946), with X = 0, Y = 1, and the latent common
cause 2: `(3, [:: (0, 1); (2, 0); (2, 1)], [:: 2])`. It is not identifiable (SP08
Theorem 10, p. 1949):

```
(0, (3, [:: (0, 1); (2, 0); (2, 1)], [:: 2]), [:: 0], [:: 1], false)
```

The same graph as a d-separation case: X and Y are not d-separated by the empty set:

```
(0, (3, [:: (0, 1); (2, 0); (2, 1)], [:: 2]), [:: 0], [:: 1], [::], false)
```

The front-door graph of SP08 Fig. 2 (e) (p. 1948), with X = 0, Z = 1, Y = 2, the latent
3, and the front-door formula ∑_z P(z | x) ∑_{x′} P(y | z, x′) P(x′) (SP08 p. 1949): the
inner sum rebinds vertex 0.

```
fSum [:: 1]
  (fMul (fP [:: 1] [:: 0] [::])
        (fSum [:: 0] (fMul (fP [:: 2] [:: 0; 1] [::]) (fP [:: 0] [::] [::]))))
```

A model of this graph, all variables binary: the latent 3 has law (1/2, 1/2) and the
observed vertices have the tables `0: [:: 0; 1]` (X copies the latent), `1: [:: 0; 1]` (Z
copies X), `2: [:: 0; 1; 1; 0]` (Y = Z xor latent, parents 1 < 3). It is not positive (Z
always equals X), so a formula case would use a softened model with latent error terms,
for example a latent vertex 4 with law (1/4, 3/4) as a second parent of Z.

## Changes

Format version 2 (unit R7) differs from version 1 (unit R1) in section 6 only: the
version line is `2`; a new item `corpus_controls` follows `corpus_counts`; the pass rule
now requires that the disagreeing cases be exactly the controls, and every case to be
well-formed; at most 3000 cases per list (was 2000); graphs of at most 12 vertices
(new). Sections 1–5 and 7 are unchanged; the formula list may be empty, but the file
still defines `formula_cases`.

Unit R8 (format version 2, unchanged) amends sections 5.3 and 5.4, by decision of the
main session: a formula need no longer be **closed for** `X ∪ Y`. Its free vertices must be
observed and may lie outside `X ∪ Y`; for those, `W`, the expected answer is about every
value `w` of `W` (the stronger reading). Section 5.4 now also fixes how a zero denominator
is reported (it makes the case fail, before positivity is looked at), and the details
printed for a failing formula case. The file of section 6 is unchanged; `corpus/Run.v`
prints the details after the failure list.
