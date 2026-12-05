# Phase 4: material for an adversarial review of G1, G2, G4, G6 and G7

This document asks a reviewer to try to break five claims that came out of phase 4 of
PearlDoCalculus, a Lean 4 formalization of causal identification. Each claim says that a
published algorithm or lemma on counterfactual identification has a problem:

* **G1**: ID\* line 8 needs minimized subscripts.
* **G2**: the subscript of ID\* line 6 can assign two values to one variable.
* **G4**: IDC\* line 4 has no conditioning set.
* **G6**: IDC\*, with G4 repaired, is incomplete.
* **G7**: CLB21 Lemma 3's "if and only if" fails in one direction under each reading.

None of them is claimed as a finding anywhere yet. They are *suspected* errata (G1, G2,
G4) or *suspected* findings (G6, G7) until this review is done.

*Note added 5 December 2026:* the owner has retired **G6** as a claim. Its examples E2 and
(198, 2) are kept as sanity examples, and its section is kept for reference; a reviewer
need not try to break it.

The document is meant to be checked without the repository. Each item gives:
* the published text, with source and page;
* our reading of it, and the claimed problem;
* the smallest example we have, and its values;
* what is proved in Lean, and what is only computed;
* the strongest argument we know that we are wrong.

The last section lists questions for the reviewer. We would rather lose a claim than keep
a wrong one: a reviewer who shows that a claim rests on a misreading has done exactly
what we ask.

## 0. Sources

The SHA-256 prefixes identify the copies read; all were downloaded on 4 December 2026.
Page numbers are those printed on the page.

| key | source | copy | SHA-256 prefix |
|---|---|---|---|
| **SP08** | I. Shpitser and J. Pearl, "Complete identification methods for the causal hierarchy", *JMLR* 9 (2008) 1941–1979 | PDF from jmlr.org | `07579e765c025044` |
| **SP07** | I. Shpitser and J. Pearl, "What counterfactuals can be tested", *UAI 2007*, pp. 352–359 | PDF | `899d3189444298d1` |
| **CLB21** | J. Correa, S. Lee and E. Bareinboim, "Nested counterfactual identification from arbitrary surrogate experiments", *NeurIPS 2021*. Read as technical report R-79 (first version June 2021, last revision March 2025, main text and appendices), and as arXiv 2107.03190v2 (13 Sep 2021) | PDFs | R-79 `bb83cda13f060923`, arXiv `e01ad764237e9cbd` |
| **T22** | S. Tikka, "Identifying counterfactual queries with the R package cfid", arXiv 2210.14745 | LaTeX source `tikka.tex` | tar `e3c789ed62c52313` |

Quotations are verbatim. Formulas taken from PDFs are written in plain text: a subscript
is written `_{...}`, an underlined graph subscript (all edges *out of* the node removed)
is written `G′_{\underline{y_x}}`, and ligatures are restored. Where the extracted text
lost a decoration, the page image was read; that is said where it matters.

## 1. Setting and notation

These are the definitions behind every claim below. The Lean definitions they paraphrase
are named in brackets; a reader without the repository can take the paraphrase as the
definition.

* **Models.** A finite structural causal model on a DAG whose latent vertices are roots.
  Each vertex has a law on its *response functions* (maps from its parents' values to its
  own value), independent across vertices. A *unit* is one response function per vertex
  [`Ctf.SCM`]. Every finite SCM with independent noises has this form.
* **Counterfactual events.** `Y_x = y` means: `Y` takes value `y` in the unit when `X` is
  set to `x`. A conjunction of events, possibly in several worlds, is read on one unit;
  its probability is the weight of the units where it holds [`Ctf.prob`].
* **Subscripts are minimized** where we say so: `Y_x` is replaced by `Y_z`, where
  `Z = X ∩ An(Y)` in the graph without the edges into `X` (CLB21 Lemma 2). This does not
  change the event.
* **P\*** is the set of all interventional laws of the observed vertices, `P_x(v)` for
  every set `X` of observed vertices and every `x` (`X = ∅` gives the observational
  law).
* **Identifiability** of `P(γ)` [`Ctf.CtfIdentifiable`]: for every assignment of finite
  value types to the vertices, any two models that agree on P\*, with a positive observed
  law, give `P(γ)` the same value.
* **Conditional identifiability** of `P(γ | δ)` [`Ctf.CtfIdentifiableCond`]: the same,
  for the ratio `P(γ ∧ δ) / P(δ)`, whenever both models give `δ` positive probability.
* **The twin graph.** Our reading of IDC\* line 4 runs the d-separation test on a causal
  graph whose nodes are the counterfactual copies `(vertex, minimized world)` of the
  query and the response-function nodes, *without* make-cg's merges [`Ctf.twinG`]. We
  call this reading **t**. The reading **m** runs the same test on make-cg's merged
  counterfactual graph, as SP08 line 2 builds it.

**Marks.**
* **[Lean]**: proved in Lean 4 with Mathlib, standard axioms only (`propext`,
  `Classical.choice`, `Quot.sound`). The statements are frozen at tag v4.363.
* **[Lean #eval]**: computed by evaluating a Lean definition. This is not a theorem.
* **[Python]**: exact rational arithmetic in the project's check scripts, committed with
  their output in `verification/`:
  * D5 and D6 in `phase4_checks.py`;
  * D9 in `phase4_idc_reference.py`;
  * D10 in `phase4_review_checks.py`, which prints every number in this document that the
    others do not, by part (a) to (f).

  The random models are binary.
* **[hand]**: an argument given here in full.

The numerical checks use binary variables. A Lean statement "identifiable" quantifies
over all finite value types. Where the two can differ, it matters (G7, E1).

## Summary

| | claim | status | proved in Lean | computed only | strongest counterargument |
|---|---|---|---|---|---|
| G1 | ID\* line 8 needs minimized subscripts | suspected erratum | the printed line 8 fails on an identifiable query | the value `8/63` in one model | already published by T22; SP08 p. 1958 and p. 1963 minimize |
| G2 | the line-6 subscript can assign two values to one variable | suspected erratum | the literal subscript is ill-formed on an identifiable query | the value `8/63` in one model | an "own subscript wins" convention makes it well-formed |
| G4 | IDC\* line 4 needs the conditioning set `δ′ ∖ {y_x}`, and δ′ needs the substitution too | suspected erratum; a glitch in line 4 confirmed by email | the printed test passes, the conditioned one fails, and the two answers differ in a positive model | the second part (D6b) | a typo in the figure: Thm 20, cited by the proof, has the set |
| G6 | IDC\* with G4 repaired is incomplete | suspected finding | the repaired IDC\* is sound; it returns true on (198, 2) by `#eval` | that IDC\* fails on E2 (`#eval`) and on (198, 2) under m (Python) | it may come from a repair that is too strong; a finer test may be complete |
| G7 | CLB21 Lemma 3's "iff" fails in one direction under each reading of "identifiable" | suspected finding | nothing | the D9 counts | under a distribution-level reading of both sides, no counterexample is known |

## G1. ID\* line 8 needs minimized subscripts

### Published text

SP08, Fig. 12, p. 1961 (SP07 Fig. 2, p. 356, is the same here):

```
7 if C(G′) = {S} then,
8   if (∃x, x′) s.t. x ≠ x′, x ∈ sub(S), x′ ∈ ev(S), throw FAIL
9   else, let x = ∪ sub(S)
    return P_x(var(S))
```

SP08 p. 1962: "sub(.) returns the set of subscripts, var(.) the set of variables, and
ev(.) the set of values (either set or observed) appearing in a given counterfactual
conjunction".

SP08 p. 1959, Fig. 10, make-cg: "Let π be a topological ordering of nodes in G′, let
γ′ := γ. • Apply Lemmas 24 and 25, in order π, to each observable node pair α, β derived
from the same variable in G. For each α, β that are the same, do: – Let G′ be modified as
specified in Lemma 25. – Modify γ′ by renaming all occurrences of β to α."

SP08 Thm 32, p. 1966: "P∗, G ⊬id P(γ) if and only if there exists a C-component
S ⊆ An(γ′)_{Gγ} where some X ∈ Pa(S) is set to x while at the same time either X is also
a parent of another node in S and is set to another value x′, or S contains a variable
derived from X which is observed to be x′."

### Our reading

`sub(S)` is read on the events of `γ′` as make-cg returns them. Fig. 10 renames only
merged nodes, so an unmerged event keeps the subscript it was given, including
subscript variables that are not its ancestors.

### Claimed problem

Line 8 can see a conflict in a subscript variable that does not affect the event, and
fail on an identifiable query. Minimizing the subscripts before line 7 (CLB21 Lemma 2)
removes it. Thm 32 says "X ∈ Pa(S)", so it already assumes minimized subscripts.

### Smallest example (D5a)

* **Graph and query:** `X → Z → Y`, `X ↔ Y`, and `P(y_{x,z}, x′)` with `x ≠ x′`.
* **Identifiable [hand].**
  * `Z` is set, so `X` affects `Y_{x,z}` only through `Z`. Hence `Y_{x,z} = Y_z`.
  * `X` is not a descendant of `Z`, so `X = X_z`.
  * So `P(y_{x,z}, x′) = P(Y_z = y, X_z = x′) = P_z(y, x′)`, an element of P\*.
* **Printed algorithm [hand].**
  * The counterfactual graph has one C-component `S = {Y_{x,z}, X}`, joined by `X ↔ Y`.
  * `x ∈ sub(S)` and `x′ ∈ ev(S)`, so line 8 fails.
* **Values [Python, D5a]:** `8/63` directly, `8/63` from ID\* with minimized subscripts,
  and FAIL from ID\* as printed.

### What is checked

* **[Lean]**
  * `Examples.CtfIdStar.g1_witness` proves two things about this query: our encoding of
    the printed line 8 (`Ctf.lit8Fail`) reports the conflict, and the query is
    identifiable for every choice of finite value types.
  * Identifiability comes from `Ctf.idStar_iff`, the soundness and completeness of ID\*
    with minimized subscripts.
* **Numerical only [Python]:** the values above, and the count. In D5, 72 of 2 060
  identifiable queries fail this way.

### Strongest argument that we are wrong

* **G1 is already published.** T22, subsection "Examples on the identifiability
  algorithm", says: "when line 7 is reached, redundant subscripts should be removed,
  i.e., those subscript variables that are not ancestors of the counterfactual variables
  in γ′ in the counterfactual graph G′. Otherwise, a conflict may be found erroneously on
  line 8. This operation was not formally included in the algorithm by shpitser2007, but
  nonetheless carried out in a running example by shpitser2008." So G1 is at most a
  confirmation of a known erratum.
* **SP08 minimizes elsewhere.**
  * On p. 1958, a merged node's subscript is minimized: "the subscript of ω contains
    those fixed variables which are ancestors of ω in the graph G′ of M′. Formally the
    subscript is w, where W = An(ω)_{G′} ∩ sub(γ)".
  * The worked example on p. 1963 says "which can be simplified by removing redundant
    subscripts to P(y_{z,w}, x′)P(w_x)".

  If the p. 1958 rule is meant for every node, then make-cg already minimizes and G1 is
  not a problem with SP08. Against this: Fig. 10 renames only merged nodes.

### Related, not under review

The printed line 8 also misses a conflict between two *subscript* values, which Thm 32's
first case covers. On `X → Y`, `P(y_x, y′_{x′})` is not identifiable, but
`x, x′ ∈ sub(S)` and `ev(S) = {y, y′}`. In Lean: `Examples.CtfIdStar.pns_lit8` and
`pns_not_identifiable`. Our ID\* follows Thm 32 here.

## G2. The line-6 subscript can assign two values to one variable

### Published text

SP08, Fig. 12, p. 1961: "6 if C(G′) = {S1, ..., Sk}, return Σ_{V(G′)∖γ′} ∏_i ID*(G,
s^i_{v(G′)∖s^i})".

SP08 p. 1962:
* "V(G′) is the set of observable nodes of G′ not fixed by interventions."
* "the term s^i_{v(g′)∖s^i} stands for the event "the node set S^i attains values s^i
  under the intervention do(v(g′)∖s^i)," in other words under the intervention where we
  fix the values of all observable nodes in G′ except those in S^i."

### Our reading

* The nodes of `S^i` keep their own subscripts.
* The intervention `do(v(g′) ∖ s^i)` adds the values of all other unfixed nodes of
  `G′`.
* Two nodes of `G′` can be copies of one variable with different values, and a node's
  own subscript can disagree with the added values. Then the subscript is not an
  intervention.

### Claimed problem

* The literal term is ill-formed on some identifiable queries.
* The reading that works subscripts each node by the values of its own parents in `G′`.
  This is exactly CLB21's ctf-factor (Def. 4, Thm 1).

### Smallest example (D5b)

* **Graph and query:** `X → W → Y`, `X ↔ Y`, and `P(x′, y_x)` with `x ≠ x′`: the effect
  of treatment on the treated, through a mediator.
* **The counterfactual graph** has the unfixed nodes `X` (value `x′`), `W_x` (summed)
  and `Y_x`. Its C-components are `{X, Y_x}` and `{W_x}`.
* **The literal term for `{W_x}`** is `W_x` under `do(X = x′, Y = y)`. Together with its
  own subscript, this sets `X` to both `x` and `x′`.
* **Identifiable [hand].**
  * `Y_x = Y_{W_x}`, by composition, since `X` affects `Y` only through `W`.
  * `W_x` depends only on `W`'s own noise, while `X` and `Y_w` do not depend on it.
  * So `P(x′, y_x) = Σ_w P(W_x = w) P(X = x′, Y_w = y) = Σ_w P_x(w) P_w(x′, y)`.
* **Values [Python, D5b]:** `8/63` directly, `8/63` by the parents reading, and `8/63`
  by the formula above.

### What is checked

* **[Lean]**
  * `Examples.CtfIdStar.g2_witness` proves two things about this query: our encoding of
    the literal subscript (`Ctf.lit6IllFormed`) assigns two values to one variable, and
    the query is identifiable for every choice of finite value types.
  * Identifiability comes from `Ctf.idStar_iff`.
* **Numerical only [Python]:**
  * the values above;
  * in D5, the literal reading is ill-formed on 241 queries, 81 of them identifiable;
  * with the parents reading, all 2 060 identified values are correct.

### Strongest argument that we are wrong

* **An "own subscript wins" convention.** Suppose that on a conflict, a node's own
  subscript takes precedence over the outer intervention.
  * Then the term for `{W_x}` is `W_{x,y}`, which is `W_x`, because `Y` is not an
    ancestor of `W`.
  * The term for `{X, Y_x}` is `(X_w, Y_{x,w})`, which is `(X, Y_w)` after minimization.
  * Both agree with the parents reading.

  We have not tested this reading in general, nor looked for such a convention in Pearl
  (2000). If it is standard, G2 is an unstated convention, not an error.
* **The authors' own example uses the parents reading.** SP08 p. 1963:
  "P(y_{x,z}, w_{x,z}, x′) = P(y_{x,z,w}, x′_w)P(w_{x,z})". Here the factor of
  `{W_{x,z}}` takes no values from the other component.
* **T22 has a reading.** T22's description of ID\*: "the intervention do(v(G′) ∖ s^i)
  should be understood as merging of the subscripts". This does not say what happens on
  a conflict.

## G4. IDC\* line 4 has no conditioning set

### Published text

SP08, Fig. 12, p. 1961, read from the page image (the underline is lost in the extracted
text):

```
4 if (∃y_x ∈ δ′) s.t. (Y_x ⊥⊥ γ′)_{G′_{\underline{y_x}}},
    return IDC*(G, γ′_{y_x}, δ′ ∖ {y_x})
5 else, let P′ = ID*(G, γ′ ∧ δ′). return P′/P′(δ)
```

SP07 Fig. 2, p. 356, has the same line 4. Its line 5 reads "ID*(G, γ ∧ δ)".

SP08 p. 1962: "G′_{\underline{y_x}} is the graph obtained from G′ by removing all outgoing
arcs from Y_x; γ′_{y_x} is obtained from γ′ by replacing all descendant variables W_z of
Y_x in γ′ by W_{z,y}."

SP08 p. 1963: "Here in IDC*, we move a counterfactual value assignment Y_x = y from being
observed (that is being a part of δ), to being fixed (that is appearing in every
subscript of γ′) if there are no back-door paths from Y_x to the counterfactual of
interest γ′."

The interventional counterpart, IDC, SP08 Fig. 7, p. 1954 (decorations read from the page
image): "1 if (∃Z ∈ Z)(Y ⊥⊥ Z | X, Z ∖ {Z})_{G_{\overline{x}, \underline{z}}}, return IDC(y,
x ∪ {z}, z ∖ {z}, P, G). 2 else let P′ = ID(y ∪ z, x, P, G). return P′/Σ_y P′."

SP08 Theorem 20, p. 1954: "For any G and any conditional effect P_x(y|w) there exists a
unique maximal set Z = {Z ∈ W | P_x(y|w) = P_{x,z}(y|w ∖ {z})} such that rule 2 applies to
Z in G for P_x(y|w)."

The soundness proof of IDC\*, SP08 Thm 26(b), p. 1975: "Theorem 20 shows how an operation
similar to line 4 is sound by rule 2 of do-calculus (Pearl, 1995) when applied in a
causal diagram. But we know that the counterfactual graph is just a causal diagram for a
model where some nodes share functions, so the same reasoning applies. The rest is
straightforward."

### Our reading

The test in line 4 is an unconditional d-separation of `Y_x` from `γ′` in `G′` without
the edges out of `Y_x`. The move subscripts the descendants of `Y_x` in `γ′` only, as
the p. 1962 definition of `γ′_{y_x}` says.

### Claimed problem

There are two parts.
1. **The conditioning set.** Rule 2 of the do-calculus, which the soundness proof
   invokes, needs the remaining evidence as conditioning set. That set is
   `δ′ ∖ {y_x}`, as in IDC line 1. Without it, line 4 can move an event and change the
   answer.
2. **The substitution in δ′.** The move must also subscript the events of `δ′` that
   descend from `Y_x`. Otherwise the algorithm can fail on identifiable queries, though
   it gives no wrong value.

### Smallest example (D6a)

* **Graph:** no directed edges between observed vertices; `Z ↔ C ↔ Y`, with latent roots
  `U₁ → Z, C` and `U₂ → C, Y`.
* **Query:** `P(y | z, c)`, so `γ′ = {y}` and `δ′ = {z, c}`. There is one world, so
  `G′` is the graph itself.
* **The printed test for `z`:**
  * the only path `Y ← U₂ → C ← U₁ → Z` has a collider at `C`, so `Y ⊥⊥ Z` with no
    conditioning set;
  * `Z` has no outgoing edges to remove;
  * so line 4 moves `z` and answers `P(y_z | c)`, which is `P(y | c)` because `Z` has no
    descendants.
* **The repaired test** conditions on `C`, which opens the collider, so nothing moves.
* **Values [Lean].**
  * The model: `U₁` and `U₂` are fair coins, and `Z`, `C`, `Y` equal `U₁`, `U₁ xor U₂`
    and `U₂` respectively, each with probability `3/4`, independently.
  * Every observed configuration has positive probability.
  * `P(Y=0 | Z=0, C=0) = 9/16`, while `P(Y=0 | C=0) = 1/2`.
  * A reader can check this by summing over the 32 configurations of `(U₁, U₂, Z, C, Y)`.
* **The second part (D6b) [Python].**
  * **Graph and query:** `D → Z → Y`, with `d` moved first, in `P(y | d, z)`.
  * The `δ′` event `z` must become `z_d`. Left as the factual `z`, it shares `Z`'s
    response function with `Z_d` in the next counterfactual graph.
  * Then IDC\* fails, although the value is identifiable (`4/9` in the test model).

### What is checked

* **[Lean]** `Examples.IdcStarG4.g4_witness` states four facts:
  * the printed test holds: `DSeparated ∅ Y Z`;
  * the conditioned test fails: `¬ DSeparated {C} Y Z`;
  * the observed law is positive;
  * `P(Y=0 | Z=0, C=0) ≠ P(Y=0 | C=0)`.
* **Not in Lean:** a formalization of the *printed* IDC\*. That line 4 as printed moves
  `z` is the reading above. `Ctf.idcStar_sound` proves the repaired IDC\* sound.
* **Numerical only [Python]:**
  * in D6, the printed reading gives 10 wrong values in 972 queries;
  * with both parts repaired, it gives none;
  * with the conditioning set only, it gives 1 wrong value and 19 more failures.

### Correspondence

Shpitser has confirmed by email that line 4 has a glitch. He has been told about the
conditioning-set part.

### Strongest argument that we are wrong

* **The intended test is the repaired one.** Rule 2 and IDC line 1 have the conditioning
  set, and the soundness proof cites Theorem 20, which is about rule 2. So the published
  *method* is arguably the repaired one, and G4 is a typographical omission in Fig. 12,
  repeated from SP07. That is what "erratum" means here; it is not a claim that the
  authors' method is wrong.
* **Published errata.** We found no published erratum. A web search found none, and a
  2026 paper (arXiv 2602.23541) restates IDC\* as complete. Implementations may have
  repaired it silently; we did not read their code.
* **The second part** may be implied by the recursive call, which rebuilds the
  counterfactual graph. But in D6b the rebuilt graph keeps `z` factual and fails.

## G6. IDC\*, with G4 repaired, is incomplete

### Published text

SP08 Thm 31, p. 1966: "Theorem 31 (completeness) If ID* or IDC* fail, then the
corresponding query is not identifiable from P∗."

The beginning of the proof of SP08 Thm 31(b), p. 1978 (SP07 Thm 4, p. 358, is the same):
"The difficult step is to show that after line 5 is reached, if P∗, G ⊬id P(γ, δ) then
P∗, G ⊬id P(γ|δ). If P∗, G ⊢id P(δ), this is obvious. Assume P∗, G ⊬id P(δ). Fix the S
which witnesses that for δ′ ⊆ δ, P∗, G ⊬id P(δ′). Fix some Y such that a back-door, that
is, starting with an incoming arrow, path exists from δ′ to Y in G_{γ,δ}. We want to show
that P∗, G ⊬id P(Y|δ′)."

SP08 Lemma 24, p. 1958, the merge rule of make-cg: "Assume further that for each
γ ∈ Pa(α), either f(γ) = γ, or γ and f(γ) attain the same values (whether by
observation or intervention). Then α and β are the same random variable in M_x with
observations z."

Line 5 is quoted under G4. SP08's worked example ends (p. 1963): "our query is
identifiable as P′ = Σ_w P_{z,w}(y, x′)P_x(w), and the conditional query is equal to
P′/P′(x′)". The same page calls line 5 "the analogue of line 2 of IDC", which is
"return P′/Σ_y P′" (quoted under G4). So "P′(δ)" is `P′` summed over the values of `γ`.

### Our reading

* IDC\* with G4 repaired (both parts).
* Line 4 tested on the twin graph (reading **t**, as in Lean) or on make-cg's merged
  graph (reading **m**).
* Line 5 as `ID*(γ′ ∧ δ′) / ID*(δ′)`; this is how Lean reads it.

### Claimed problem

Some queries are identifiable but IDC\* fails on them, under each reading of line 4. The
failures differ between the readings, which suggests the problem is in the algorithm,
not in one reading.

### Example E2: reading t fails, merged readings succeed

* **Graph:** `V0 → V1 → V2`, with `V0 ↔ V1` and `V1 ↔ V2`.
* **Query:**
  * `γ = (V1_{v2=1} = 1, V2 = 0)`;
  * `δ = (V1 = 1, V2_{v0=1} = 1, V2_{v1=1} = 0)`.
* **Identifiable, with value 1 [hand].** `γ` follows from `δ`:
  * `V2` is not an ancestor of `V1`, so `V1_{v2=1} = V1`, which is 1 by `δ`;
  * by composition, `V2 = V2_{v1=V1} = V2_{v1=1}`, which is 0 by `δ`.

  So `P(γ | δ) = 1` whenever `δ` is possible, in every model and for all value types.
* **Reading t [Lean #eval]:** `idcStar` returns false.
  * Line 4 moves nothing.
  * Line 5 needs both `P(γ ∧ δ)` and `P(δ)`, and neither is identifiable. At the summed
    value `V1_{v0=1} = 0`, the factor of `δ` contains `V2` under two values of its
    parent `V1` in one C-component (CLB21 Def. 6(ii)).

  Any reading of line 5 fails here, since `P′ = ID*(γ′ ∧ δ′)` already fails.
* **Reading m [Python]:** IDC\* returns 1. make-cg merges `V1_{v2=1}` with `V1`, and
  `V2` with `V2_{v1=1}` (by Lemma 24, since `V1 = 1` is observed and `v1 = 1` is set).
  So `γ`'s events become nodes of `δ`.
* **The amendment** (our proposal, not published) returns 1 [Python, D9 and D10 (d)]. It drops, before
  line 4, the events of `γ` that make-cg merges with an event of `δ`, which `δ` implies.

### Example (198, 2): merged reading fails, reading t succeeds

The name is D9's: query 2 on random graph 198.

* **Graph:** a chain `V0 → V1 → V2` with no latent variables.
* **Query:**
  * `γ = (V0_{v2=0} = 0)`, which is `V0 = 0` once minimized;
  * `δ = (V2_{v0=0} = 1, V2_{v1=0} = 1)`.
* **Identifiable [hand].** `δ` depends only on the response functions of `V1` and `V2`,
  since `V2_{v0=0} = f2(f1(0))` and `V2_{v1=0} = f2(0)`. These are independent of `V0`.
  So `P(γ | δ) = P(V0 = 0)`.
* **Values [Python, D10 (f)].** In three positive random models, `P(γ | δ)` equals `P(V0=0)`:
  `3/8`, `1/2` and `5/9`.
* **Reading t [Lean #eval, and Lean].**
  * `idcStar` returns true. This is recorded in the cache of check D9.
  * `Ctf.idcStar_sound` [Lean] then proves the query identifiable.
* **Reading m [Python, hand].**
  * make-cg merges `V1_{v0=0}` with `V1` and then `V2_{v0=0}` with `V2`, by Lemma 24,
    since `V0 = 0` is observed and `v0 = 0` is set. So `δ′ = {V2 = 1, V2_{v1=0} = 1}`.
  * For `V2`: `V0 → V1 → V2` is a path into `V2`, so the test fails.
  * For `V2_{v1=0}`: the copies share `V2`'s response function, giving
    `V2_{v1=0} ↔ V2 ← V1 ← V0`. The repaired test conditions on `V2`, which opens this
    collider, so the test fails.
  * Line 5 then fails, because `P(γ ∧ δ)` contains `V2` under two values of `V1`.
* **Without the conditioning set [Python, D10 (f)]**, reading m moves `V2_{v1=0}` and returns
  the right value. On this query, the failure comes from G4's repair.

### Counts [Python: D9, 1 209 random queries on 3 or 4 vertices, binary values]

| reading | succeeds | fails, with a non-identifiability witness | fails, certainly identifiable | fails, undecided |
|---|---|---|---|---|
| t (Lean) | 951 | 174 | 1 (E2) | 83 |
| m, line 5 as `P′` summed over `γ` (p. 1963) | 930 | 174 | 22 | 83 |
| amended | 952 | 174 | 0 | 83 |

* **What the columns mean.**
  * "Certainly identifiable" means one of two things. Either reading t succeeds, and it
    is proved sound in Lean. Or the "if" half of Lemma 3 applies under reading (A) of
    G7: Eq. (25), checked numerically on every query, writes the query as a ratio of
    sums of identifiable terms.
  * A witness is two models that share every kernel, and so agree on P\*, but give
    different conditionals.
  * No algorithm returned a wrong value.
* **Reading m's 22 failures [Python, D10 (e)].**
  * With Lean's line 5 in place of the summed `P′`, 20 of them succeed with the right
    value. So the p. 1963 reading of `P′(δ)` causes most of them.
  * The other 2 remain with minimized subscripts. (198, 2) above is one of them.
  * The reading closest to the printed text gives no wrong value. It runs merged line 4,
    minimizes subscripts at every step, returns 0 at line 3, and uses Lean's line 5. It
    succeeds on 950 queries; it fails on these 2 certainly identifiable queries and on
    257 others.

### What is checked

* **[Lean]:**
  * IDC\* with G4 repaired is sound (`Ctf.idcStar_sound`);
  * (198, 2) is identifiable, by that theorem and the `#eval`.
* **[Lean #eval]:** `idcStar` is false on E2 and true on (198, 2).
* **[hand]:** the identifiability of E2 and of (198, 2), and their values.
* **Not checked anywhere:**
  * whether reading t without the conditioning set fails on E2;
  * whether any sound line 4 is complete.

### Strongest argument that we are wrong

* **G6 is about our repair, not about SP08.**
  * The printed IDC\* is not sound (G4), so "IDC\* is incomplete" can only mean a
    repaired IDC\*.
  * On (198, 2), the failure comes from the conditioning set. A finer sound test, for
    example one that conditions on fewer events of `δ′` or on a different graph, might be
    complete.
  * Then G6 says only that *our* repair is too strong.
* **SP08's IDC\* works on make-cg's merged graph**, and E2 is solved there. The twin
  graph is our choice.

## G7. CLB21 Lemma 3: the "iff" fails in one direction under each reading

### Published text

CLB21 R-79, p. 9 (arXiv v2, p. 9, is the same, with Eq. (24) for Eq. (25)):

"**Definition 7 (Ancestral components).** Let W∗ be a set of counterfactual variables,
X∗ ⊆ W∗, and G be a causal diagram. Then the ancestral components induced by W∗, given
X∗, are sets A1∗, A2∗, ... that form a partition over An(W∗), made of unions of ancestral
sets An(W_t)_{G_{\underline{X∗(W_t)}}}, W_t ∈ W∗. Sets An(W_{1[t1]})_{G_{\underline{X∗(W_{1[t1]})}}}
and An(W_{2[t2]})_{G_{\underline{X∗(W_{2[t2]})}}} are put together if they are not disjoint
or there exists a bidirected arrow in G connecting variables in those sets."

Here "X∗(W_t) = V(‖X∗‖ ∩ An(W_t)), that is, the primitive variables in X∗ that are also
ancestors of W_t."

"**Lemma 3 (Conditional Query Reduction).** Let Y∗, X∗ be two sets of counterfactual
variables and let D∗ be the set of variables in the same ancestral component, given X∗, as
any variable in Y∗, then

P(Y∗ = y∗ | X∗ = x∗) = Σ_{d∗∖(y∗∪x∗)} P(∧_{D_t∈D∗} D_{pa_d} = d) / Σ_{d∗∖x∗} P(∧_{D_t∈D∗} D_{pa_d} = d),   (25)

where pa_d is consistent with t and d∗, for each D_t ∈ D∗. Moreover, P(Y∗ = y∗ | X∗ = x∗)
is identifiable from Z if and only if P(∧_{D_t∈D∗} D_{pa_d} = d) is identifiable from Z."

R-79 p. 9, Theorem 6: "A counterfactual probability P(Y∗ = y∗ | X∗ = x∗) is identifiable
from Z and G if and only if CTFID returns an expression for it."

R-79 p. 6, Definition 5: "A query P(Y∗ = y∗) is said to be identifiable from Z in G, if
P(Y∗ = y∗) is uniquely computable from the distributions {P_{z_j}(V)} … in any causal
model which induces G." R-79 p. 5, Definition 4: "A counterfactual factor is a
distribution of the form P(W_{1[pa1]} = w1, …, W_{l[pal]} = wl)".

The proof, R-79 pp. 19–20.
* It defines "ρ(y, x) = Σ_{d∗∖(y∗∪x∗)} P(∧_{D_t∈D∗} D_{pa_d} = d)" (Eq. 62).
* For the "only if" half it argues: "If ρ(x) = Σ_y ρ(y, x) is identifiable, then
  P(Y∗ = y∗ | X∗ = x∗) must be non-identifiable; otherwise ρ(y, x) = P(Y∗ = y∗ | X∗ = x∗)ρ(x),
  (64) contradicting the assumption that the ρ(y, x) is not identifiable."
* For the "if" half: "Clearly, if P(∧_{D_t∈D∗} D_{pa_d} = d) is identifiable, so it is
  P(Y∗ = y∗ | X∗ = x∗)."

### Our reading

With `Z` = P\*, the factor's identifiability has two readings:
* **(A) all values:** identifiable as a function of every value of `d∗ ∖ x∗`, *including
  the values of `Y∗`*, which the denominator of (25) sums over;
* **(G) the given values:** identifiable at the given `y∗`, for every value of the
  summed variables.

The query's identifiability is read per value, as in Def. 5: at the given `y∗` and `x∗`.

### Claimed problem

The "iff" fails in one direction under each reading:
* under (A), the "only if" half fails (E1);
* under (G), the "if" half fails (E3).

In the proof, step (64) yields `ρ(y, x)` only at the given `y`, which is what (G) needs.
The "if" half sums over every `y`, which is what (A) needs.

### Example E1: the "only if" half fails under reading (A)

* **Graph:** `X → Y`, `X ↔ Y`, with `X` taking at least three values.
* **Query:** `P(X = 0 | Y_{x=0} = 0)`.
* **The factor.** Definition 7 gives `D∗ = {X, Y_{x=0}}`, joined by `X ↔ Y`. The factor
  is `P(X = x′, Y_{x=0} = 0)`, and Eq. (25) reads
  `P(X=0, Y_{x=0}=0) / Σ_{x′} P(X=x′, Y_{x=0}=0)`.
* **The query is identifiable [hand].**
  * The numerator is `P(X=0, Y=0)`, by consistency.
  * The denominator is `P(Y_{x=0} = 0) = P_{x=0}(Y = 0)`, an element of P\*.
* **The factor is not identifiable at `x′ = 1` [hand; Python, D10 (a)].** Two models:
  * `U` is uniform on `{0, 1, 2}`, `X = U`, and `N` is a `Bernoulli(1/5)` noise
    independent of `U`.
  * `Y_x = f(x, U) xor N`, with `f(1, u) = [u = 0]` and `f(2, u) = 0` in both models.
  * Model A has `f(0, u) = [u = 2]`; model B has `f(0, u) = [u = 1]`.

  What the two models share and where they differ:
  * Both have the same `P(X, Y)`: `4/15` for `Y = 0` and `1/15` for `Y = 1`, at each
    `X`, so it is positive.
  * Both have the same `P_x(Y)`: `P_0(Y=1) = 2/5`, `P_1(Y=1) = 2/5`, `P_2(Y=1) = 1/5`.
  * Both give the query `4/9`.
  * `P(X = 1, Y_{x=0} = 0)` is `4/15` in A and `1/15` in B.
* **Binary `X` is different.** With binary `X` the factor *is* identifiable, since
  `P(X=1, Y_{x=0}=0) = P_{x=0}(Y=0) − P(X=0, Y=0)`. D9's random models are binary, but
  D9 decides the factor with the counterfactual check, which speaks about all value
  types. So D9's verdict "non-identifiable" for E1 means: for some value types, here
  `|X| ≥ 3`.
* **Counts [Python].** In D9, 19 queries are of this kind: reading (A) says
  non-identifiable, and the Lean-sound IDC\* identifies them.

### Example E3: the "if" half fails under reading (G)

* **Graph:** the smallest form, `X → Y`, `X ↔ Y`, all binary.
* **Query:** `P(X = 0 | Y = 1, Y_{x=0} = 1)`. D9 found the same mechanism on four
  vertices: `1 → 2`, `1 → 3`, `2 → 3`, `0 ↔ 1`, `1 ↔ 3`, with the query
  `P(V1 = 0 | V2 = 0, V3 = 1, V3_{v1=0,v2=0} = 1)`.
* **The factor.** Definition 7 gives `D∗ = {X, Y, Y_{x=0}}`: copies of `Y`, joined by
  `X ↔ Y`. The factor is `P(X = x′, Y_{x′} = 1, Y_{x=0} = 1)`.
  * At the given `x′ = 0` it is `P(X = 0, Y = 1)`, which is identifiable.
  * At `x′ = 1` it is `P(X = 1, Y_{x=1} = 1, Y_{x=0} = 1)`, which is not.
* **The query is not identifiable [hand; Python, D10 (b)].** It equals
  `P(X=0, Y=1) / [P(X=0, Y=1) + P(X=1, Y=1, Y_{x=0}=1)]`. Two models with `X` a fair
  coin and no confounding:
  * Model A has `Y_0 = Y_1 = e`, for one fair coin `e`.
  * Model B has `Y_0`, `Y_1` as independent fair coins.

  Both have independent fair `X` and `Y`, so they agree on P\* and the observed law is
  positive. But the query is `(1/4) / (1/4 + 1/4) = 1/2` in A and
  `(1/4) / (1/4 + 1/8) = 2/3` in B.
* **D9's four-vertex instance [Python, D10 (c)].** Three couplings of one random positive model
  give `23/29`, `46/67` and `23/38`. The factor at `V1 = 0` is `23/150` in all three; at
  `V1 = 1` it is `1/25`, `7/100` and `1/10`. D9 has 5 such queries.

### A related reading issue in Definition 7 [Python]

* **The problem.** Suppose the sets are merged only when they share a counterfactual
  variable or are joined by a bidirected edge. Then Eq. (25) gives wrong values on 45 of
  D9's 1 209 queries.
* **The fix.** Merging also when they share a primitive vertex, `V(·)`, gives no wrong
  value. Two copies of one vertex share its noise.
* **Our view.** "Not disjoint" may well mean at the level of primitive vertices. We list
  this for completeness, not as a claim.

### What is checked

* **[Lean]:** nothing specific to G7. The check that decides the factor's
  identifiability is proved sound and complete for all value types (`Ctf.ctfCheck_iff`),
  but it was run on these factors in Python, not in Lean.
* **[hand]:** both counterexamples, with explicit models above.
* **[Python]:** D9's counts.

### Strongest argument that we are wrong

* **A distribution-level reading of both sides.** Suppose "P(Y∗ = y∗ | X∗ = x∗) is
  identifiable" means the whole conditional law of `Y∗` at the given `x∗`.
  * Then E1 is not a counterexample: with ternary `X`, `P(X = 1 | Y_{x=0} = 0)` is not
    identifiable.
  * Under that reading together with (A), D9 found no counterexample. But D9 compared
    values only at the given `y∗`, so it did not test this reading's "only if" half.
  * Def. 4 calls a ctf-factor "a distribution", which supports (A), and E3 attacks only
    (G). So the lemma may be true as the authors meant it, with only a per-value
    statement that is too strong.
* **Theorem 6 is stated per value.** Whether Algorithm 2 (CTFID) returns an expression on
  E1 decides whether Theorem 6 is affected. We have not traced Algorithm 2 on E1.

## Questions for the reviewer

**G1**
1. Is make-cg's subscript rule on p. 1958 ("W = An(ω)_{G′} ∩ sub(γ)") meant for every
   node of `G′`, or only for merged nodes, as Fig. 10 says? If for every node, is G1
   void for SP08?
2. Is G1 fully covered by T22's remark, so that it should be cited as T22's erratum and
   not claimed at all?

**G2**

3. Is there a standard convention (SP08, SP07 or Pearl 2000) by which a node's own
   subscript takes precedence over an outer intervention on a conflict? If so, is the
   literal line 6 equivalent to the parents reading, with nothing left of G2?

**G4**

4. Is the conditioning set `δ′ ∖ {y_x}` the intended test, as in IDC line 1 and
   Theorem 20? Or is there a reading of "(Y_x ⊥⊥ γ′)_{G′_{\underline{y_x}}}" under which
   D6a is not a counterexample?
5. Is the second part, subscripting the descendants of `Y_x` in `δ′`, needed? Or does
   the recursive call make it redundant in a way our D6b misses?

**G6**

6. Is E2 identifiable as argued (`P(γ | δ) = 1` whenever `δ` is possible)? Does SP08's
   IDC\* on make-cg's merged graph solve it, as our reading m does?
7. Is (198, 2) identifiable with value `P(V0 = 0)`? Is our account of the merged reading
   right, with the repaired test failing on both events of `δ′`?
8. Is there a *sound* line 4, with a finer conditioning set or a test on another graph,
   that succeeds on both E2 and (198, 2)? If so, G6 would only say that our repair is
   too strong.
9. In the proof of Thm 31(b), the step "Fix some Y such that a back-door … path exists
   from δ′ to Y in G_{γ,δ}" uses a graph whose merges are valid only together with `γ`.
   Is this where the proof breaks on (198, 2)? Where does it break on E2?
10. Is line 5's "P′/P′(δ)" meant as `P′` summed over the values of `γ` (as in the p. 1963
    example) or as `ID*(δ′)`? The first reading fails on 20 more of D9's queries.

**G7**

11. Which notion of identifiability does Lemma 3 use: per value (Def. 5), or for the whole
    conditional law? And which notion does it use for the factor: (A), (G) or another?
12. Under the per-value reading, is E1 (with `|X| ≥ 3`) a correct counterexample to the
    "only if" half? Does Algorithm 2 return an expression for E1?
13. Under the whole-law reading of the query and reading (A) of the factor, is Lemma 3
    true? Does the proof go through, given that step (64) works at the given `y` only?
14. In Definition 7, does "not disjoint" mean sharing a counterfactual variable or
    sharing a primitive vertex?

**General**

15. Are any of these covered by an erratum, a later version (R-79 was revised in March
    2025; its Lemma 3 statement is the same as in arXiv v2) or a paper we did not read?
    We did not read Avin, Shpitser and Pearl (2005), or Lee, Correa and Bareinboim (2019).
16. Our identifiability quantifies over all finite value types and assumes a positive
    observed law. Each witness above has a positive observed law. Can the different
    assumptions of SP08 and CLB21 (no positivity; fixed domains) change any verdict?
