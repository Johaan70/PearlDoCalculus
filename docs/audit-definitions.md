# An adversarial audit of the definitions behind three headline results

*Unit E1, written at tag `v5.1`. Documents only: no Lean file, workflow or frozen file was
changed. The purpose is to find every place where the Lean statement of a headline result
says something other than the result in the literature it is named after, and to say in
which direction each difference cuts.*

The three results:

* `Hedge.idCheck_iff` (`PearlDoCalculus/Hedge/Complete.lean:152`): the ID check is sound
  and complete, with the latents as roots;
* `ADMG.idCheck_iff_general` (`PearlDoCalculus/ADMG/Complete.lean:562`): the same, for any
  latent DAG;
* `Ctf.idcStarM_sound` (`PearlDoCalculus/Ctf/IdcMerged.lean:499`): the amended IDC\* with
  merging is sound for identifiability of `P(γ | δ)` from `P*`.

## 0. Marks, sources and how to read this file

Every claim below carries one mark:

| mark | meaning |
|---|---|
| **[checked]** | read in the source during this unit: the Lean text at the line given, or the paper's text at the page given (quoted) |
| **[inferred]** | argued in this file from checked facts; not read verbatim, not proved in Lean |

A **[checked]** mark on a computation (section 2.5, attempt 1) means the numbers were
computed during this unit and can be redone by hand; the script was not committed.

**Sources.** The papers were read in their text, extracted from the PDF with `pypdf`.

| short name | source | page numbers used |
|---|---|---|
| **TP02** | J. Tian, J. Pearl, "A general identification condition for causal effects", *AAAI-02*, pp. 567–573 | printed proceedings pages |
| **SP06a** | I. Shpitser, J. Pearl, "Identification of joint interventional distributions in recursive semi-Markovian causal models", *AAAI-06*, pp. 1219–1226 | printed proceedings pages |
| **SP06b** | I. Shpitser, J. Pearl, "Identification of conditional interventional distributions", *UAI 2006*; arXiv:1206.6876 | pages of the arXiv PDF |
| **SP08** | I. Shpitser, J. Pearl, "Complete identification methods for the causal hierarchy", *JMLR* 9 (2008) 1941–1979 | journal pages |

SP06b is the paper `docs/definitions.md` calls "SP06". The owner's brief says "Shpitser and
Pearl (2006)" for the ID result; that is SP06a (the ID algorithm, its soundness and
completeness), so both 2006 papers were read. Where they agree they are cited together as
SP06a/b.

**Summary of the findings** (each is argued below):

1. **Positivity (owner's point d): the Lean condition matches TP02 and SP08, and is
   stronger than SP06a and SP06b.** Both 2006 papers say in so many words that they do
   *not* assume `P(v) > 0` [checked]. So the class of models that Lean's `Identifiable`
   compares is smaller than SP06's. This makes Lean's soundness half weaker than SP06's
   (as SP06 states it) and the completeness half at least as strong. Section 2.5, attempt 1
   shows that the positivity assumption cannot simply be dropped: with SP06a's Definition 2
   and Lemma 1 read literally and without positivity, the front-door effect is not
   identifiable, though ID returns the front-door formula for it.
2. **Finite latent values (owner's point b): SP06a assumes them too.** SP06a, p. 1220:
   "we assume all variable domains are finite" [checked]. TP02 and SP08 write the
   distribution of the latents as a sum over `u` [checked], so they too have discrete
   latents in mind, without saying "finite". None of the four sources claims soundness for
   continuous latents. So the premise "the literature's soundness holds for arbitrary latent
   distributions, continuous ones included" is not what these sources state. Lean's
   soundness covers exactly SP06a's class on this point, and less than SP08's or TP02's
   only if those are read as allowing countably infinite latents. The soundness proof would
   extend to arbitrary latents by a reduction to finite latents (section 2.4) [inferred].
3. **Value sets (owner's point a): confirmed.** The quantifier `∀ α` in `idCheck_iff` in
   effect ranges over families of finite nonempty types; for an infinite `α v` there is no
   model, and `Identifiable` holds vacuously (section 1.6) [checked].
4. **Instances in the model (owner's point c): harmless** (section 1.7) [checked].
5. **The completeness witness has 4-valued observed variables**, not binary ones as in the
   literature's proofs (section 2.3, row D9) [checked]. "Not identifiable" in Lean means
   "not identifiable for some finite value sets", and the theorem does not say which.
6. **`Identifiable` is "determined by", not "computable from".** SP06a/b define
   identifiability as "(uniquely) computable" [checked]. Lean's soundness half proves only
   that the effect is a function of the observed law; the expression is elsewhere
   (`DoCalc.docalc_complete`, with the latents as roots) [checked].
7. **For counterfactuals the per-latent-DAG gap is not closed in Lean.** For the ID check,
   `ADMG.effect_eq_of_proj` and `ADMG.effect_eq_of_proj_sum` show that a yes covers all
   latent DAGs with the same diagram. No such theorem exists for `idcStarM`
   (section 4.3, row C6) [checked: `PearlDoCalculus/Ctf/` has no file that uses `latReach`
   or a diagram]. Section 4.5 shows how SP08's class is still reached by applying
   `idcStarM_sound` to one particular latent DAG [inferred].
8. **`idcStarM_sound` is soundness only.** It has no completeness half; the related exactness
   result `idcStarM_exact` needs extra hypotheses (outside the residual, `zeroQ` false), and
   conjecture R_M is open (`docs/reviewers-guide.md`, section 4) [checked].

---

## 1. The definitions shared by the two ID results

### 1.1 `CausalModel` [checked]

`PearlDoCalculus/CausalModel.lean:57`:

```lean
structure CausalModel (G : DAG V) (α : V → Type v) where
  fin : ∀ v, Fintype (α v)
  deq : ∀ v, DecidableEq (α v)
  kernel : ∀ v, (∀ u : {u // u ∈ G.parents v}, α u.1) → PMF (α v)
```

Read literally: a model on the DAG `G` (with `V` a `Fintype` with decidable equality, so
finitely many vertices) gives

* a `Fintype` structure on every value type `α v`, *latent vertices included* (nothing in
  the structure distinguishes latent from observed vertices; that distinction is the
  `Finset` `U` of the theorems);
* decidable equality on every `α v`;
* for every vertex `v` and every assignment of values to the parents of `v` in `G`, a
  probability mass function on `α v`.

So a kernel can read only the parents (the type forbids anything else), may ignore some of
them, and has no separate noise: every kernel is a stochastic map. A `PMF` is a function
into `[0, ∞]` with sum 1, so a model with an empty `α v` does not exist (section 1.6).

### 1.2 `fullJoint` and `marginal` [checked]

`CausalModel.lean:318` and `:328`. `fullJoint M` is a `PMF` on assignments of all
vertices, built by `jointUpTo`, rank by rank; `marginal M S` is its push-forward along the
restriction to `S`. The lemma `fullJoint_apply_prod` (`Soundness/AncestralReduction.lean:204`)
proves that the joint is the product of the kernels, `P(v) = ∏ P(vᵢ | paᵢ)`, so the
recursive definition is the factorization of TP02 eq. (2), p. 568, over all vertices,
latents included; the observed law is its marginal, which is TP02 eq. (4), p. 568, when the
latents are roots (`docs/definitions.md`, section 2).

### 1.3 `cutIn` and `doModel` [checked]

`DoCalculus.lean:46` and `:78`. `cutIn G X` keeps the edge `u → v` iff it is in `G` and
`v ∉ X`; the rank is unchanged. `doModel M X x` is a model on `cutIn G X` with the same
`fin` and `deq`, the point mass at `x v` as kernel of each `v ∈ X`, and the kernel of `M`
elsewhere. `doModel_fullJoint` (`DoCalculus.lean:107`) is the truncated factorization,
TP02 eq. (3) and (5), p. 568. SP06a p. 1220–1221: "`F_x` is obtained by replacing `f_X ∈ F`
for every `X ∈ X` with a new function that outputs a constant value `x` given by `do(x)`."
The two agree; `doModel` also allows `X` to contain latents, but every theorem below
assumes `X ⊆ Uᶜ`.

### 1.4 `Identifiable` [checked]

`Identification/Basic.lean:54`:

```lean
def Identifiable (G : DAG V) (α : V → Type*) (O X Y : Finset V) : Prop :=
  ∀ M₁ M₂ : G.CausalModel α, M₁.marginal O = M₂.marginal O →
    (∀ a, M₁.marginal O a ≠ 0) →
    ∀ t : Assignment (α := α) (Y ∪ X),
      (doModel M₁ X (t.restrict _)).marginal Y (t.restrict _) =
      (doModel M₂ X (t.restrict _)).marginal Y (t.restrict _)
```

(the subset proofs abbreviated `_`). Read literally:

* **The class.** Two models on the *same* DAG `G` (latents as vertices of `G`), with the
  *same* family of value types `α` (latent value types included).
* **The premise.** Equal marginals on `O`, and the marginal of `M₁` on `O` nonzero at
  *every* assignment `a` of `O`, i.e. at every point of the product `∏_{v ∈ O} α v`. Since
  the marginals are equal, `M₂`'s is positive too.
* **The conclusion.** For every assignment `t` of `Y ∪ X`, the same value of
  `P(Y = t_Y | do(X = t_X))`. This is an equality of numbers, for every `x`, including `x`
  of probability zero (which positivity rules out anyway when `X ⊆ O`).
* **What it is not.** It says nothing about computing the effect: it says that the effect
  is a function of the observed law on the class. It does not say the effect is the same
  for models on *different* latent DAGs, or with different latent value types.

In the theorems, `O = Uᶜ`.

### 1.5 The literature's definitions [checked]

* **TP02**, Definition 1, p. 569: "The causal effect of a set of variables T on a disjoint
  set of variables S is said to be identifiable from a graph G if the quantity `P_t(s)` can
  be computed uniquely from any positive probability of the observed variables—that is, if
  `P^{M1}_t(s) = P^{M2}_t(s)` for every pair of models M1 and M2 with
  `P^{M1}(v) = P^{M2}(v) > 0` and `G(M1) = G(M2) = G`."
  The models (p. 568): "Assuming that no U variable is a descendant of any V variable
  (called a semi-Markovian model), the observed probability distribution, `P(v)`, becomes a
  mixture of products: `P(v) = Σ_u ∏_i P(vᵢ | paᵢ, uᵢ) P(u)` (4)", and "our
  semi-Markovian model consists of five elements `M = ⟨V, U, G_VU, P(vᵢ | paᵢ, uᵢ), P(u)⟩`".
  G is the graph with bidirected edges (p. 569): "A bidirected edge between nodes `Vᵢ` and
  `Vⱼ` represents the presence (in `G_VU`) of a divergent path `Vᵢ ← U_k → Vⱼ` going
  strictly through elements of U."
* **SP06a**, p. 1220: "A probabilistic causal model is a tuple `M = ⟨U, V, F, P(U)⟩`,
  where V is a set of observable variables, U is a set of unobservable variables
  distributed according to `P(U)`, and F is a set of functions." Then: "For the purposes
  of this paper, we assume all variable domains are finite, and `P(U) = ∏ᵢ P(Uᵢ)`." And:
  "Sometimes it is assumed `P(V)` is a positive distribution. In this paper we do not make
  this assumption. Thus, we must make sure that for every distribution `P(W|Z)` that we
  consider, `P(Z)` must be positive. [...] Furthermore, for any action `do(x)` that we
  consider, it must be the case that `P(x | Pa(X)_G \ X) > 0` otherwise the distribution
  `P_x(V)` is not well defined [Pearl, 2000]."
  Definition 2, p. 1221: "The causal effect of an action `do(x)` on a set of variables Y
  such that `Y ∩ X = ∅` is said to be identifiable from P in G if `P_x(Y)` is (uniquely)
  computable from `P(V)` in any causal model which induces G."
  Lemma 1, p. 1221: "Assume there exist two causal models `M¹` and `M²` with the same
  induced graph G such that `P¹(V) = P²(V)`, `P¹(x | Pa(X)_G \ X) > 0`, and
  `P¹_x(Y) ≠ P²_x(Y)`. Then `P_x(y)` is not identifiable in G." Its proof: "No function
  from P to `P_x(y)` can exist by assumption, let alone a computable function."
  The induced graph (p. 1220): "a bidirected edge between nodes X and Y if `f_X` and `f_Y`
  both possibly use the value of some variable in U".
  Theorem 5 (soundness), p. 1225: "Whenever ID returns an expression for `P_x(y)`, it is
  correct." Corollary 2 (completeness), p. 1225: "ID is complete."
  On positivity of the counterexamples, p. 1220: "One of the contributions of this paper is
  a simpler proof of the same result, using non-positive distributions." The bow, p. 1221:
  "Note that while P is non-positive, it is straightforward to modify the proof for the
  positive case". Theorem 3's proof, p. 1222: "We construct two models with binary nodes."
* **SP06b**, p. 2: "Sometimes it is assumed P(V) is a positive distribution. In this paper
  we do not make this assumption." Definition 2, p. 3: "[...] identifiable from P in G if
  `P_x(y|z)` is (uniquely) computable from P in any causal model which induces G."
  Lemma 1, p. 3, adds `P¹_x(z) > 0, P²_x(z) > 0` to SP06a's conditions.
* **SP08**, Definition 2, p. 1945: "Consider a class of models M with a description T, and
  objects φ and θ computable from each model. We say that φ is θ-identified in T if φ is
  uniquely computable from θ in any M ∈ M. In this case all models in M which agree on θ
  will also agree on φ." p. 1945: "T corresponds to a given graph." The model class,
  p. 1944: "we make two additional assumptions in this paper. The first is that
  `P(u) = ∏_{uᵢ ∈ u} P(uᵢ)`, and each `Uᵢ ∈ U` is used in at most two functions in F. The
  second is that all induced graphs must be acyclic." Footnote 1, p. 1944: "Our results
  are generalizable to other `P(u)` distributions which may not have such a simple form,
  but which can be represented by a set of bidirected arcs [...]". Positivity: p. 1962,
  "IDC did not have an equivalent line, since we can assume `P(v)` is positive"; p. 1967,
  "In the proofs presented here, we will construct the distributions which make up our set
  of premises to be positive." Theorem 18, p. 1953: "ID is complete." Theorem 19 (hedge
  criterion), p. 1953: "`P(v), G ⊬_id P(y | do(x))` if and only if G contains a hedge for
  some `P(y′ | do(x′))`, where `y′ ⊆ y`, `x′ ⊆ x`." Theorem 38 (soundness), p. 1970:
  "Whenever ID returns an expression for `P_x(y)`, it is correct."

None of the four says that the variables may be continuous; SP06a is the only one that
says "finite" [checked: searched each text for "finite", "discrete", "continuous"].

### 1.6 Owner's point (a): the quantifier over value types [checked]

`idCheck_iff` quantifies `∀ (α : V → Type) [∀ v, Nonempty (α v)]`. The `Fintype`
structure is not a hypothesis of the theorem but a field of the model. So:

* If some `α v` is infinite, `Fintype (α v)` has no element (Mathlib
  `isEmpty_fintype : IsEmpty (Fintype α) ↔ Infinite α`,
  `Mathlib/Data/Fintype/EquivFin.lean:408`), so `G.CausalModel α` is empty, and
  `Identifiable G α Uᶜ X Y` is true vacuously, for every `G, X, Y`.
* If some `α v` were empty, there would be no model either: take such a `v` of least rank;
  all its parents have nonempty types, so the assignments of its parents form a nonempty
  type, and the kernel would give a `PMF` on an empty type, which does not exist
  [inferred; the theorem excludes this case by `Nonempty` anyway].
* Universe: `α v : Type`. Every finite set is in bijection with some `Fin n : Type`, and
  `Identifiable` is invariant under renaming values [inferred], so nothing is lost.

**Precise statement.** `idCheck_iff` is logically equivalent to the same statement with
the quantifier restricted to families `α` with every `α v` finite and nonempty:

* `→`: for finite `α` this is the restricted statement; for any other `α` it is vacuous.
* `←`: the hypothesis "`Identifiable` for all `α`" holds iff it holds for all finite
  nonempty `α` (the others are vacuous), and the proof uses only one finite witness,
  `PM.Val2 U` (`Hedge/Product.lean:78`).

So the theorem is about finite value sets only, and it does not hide that: but the
vacuous instances mean that the reading "identifiable for *all* value types, infinite ones
included" is wrong, since for infinite types nothing is claimed. The same holds for
`idCheck_iff_general`. For `idcStarM_sound` the `Fintype` instances are hypotheses of the
theorem, so it simply cannot be applied to infinite `β` (section 4.1).

### 1.7 Owner's point (c): instances carried by the model [checked]

Each `CausalModel` carries `fin : ∀ v, Fintype (α v)` and `deq : ∀ v, DecidableEq (α v)`.
Two models with the same kernels but different instance fields would be different terms.
This cannot matter:

* `Fintype α` is a subsingleton: Mathlib instance `Fintype.subsingleton`
  (`Mathlib/Data/Fintype/Defs.lean:258`), checked with `#synth Subsingleton (Fintype Bool)`.
* `DecidableEq α` is a subsingleton: `#synth Subsingleton (DecidableEq Bool)` finds
  `Pi.instSubsingleton`, built from `instSubsingletonDecidable` (Lean core:
  `Subsingleton (Decidable p)`).

So any two values of the fields are equal, and any statement about a model is the same
for every choice. Moreover, `Identifiable` compares only `PMF`s (`marginal`) and their
values, whose types (`Assignment`, `PMF`) do not mention the instances; `doModel` copies the
instances of the model it starts from (`fin := M.fin`). The `Fintype` field restricts which
`α` have models (section 1.6), and that is its only effect on the statements.

---

## 2. `Hedge.idCheck_iff`

### 2.1 The statement, read literally [checked]

`Hedge/Complete.lean:152`:

```lean
theorem idCheck_iff (G : DAG V) (U X Y : Finset V) (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u)
    (hXO : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ) (hXY : ∀ y ∈ Y, y ∉ X) :
    idCheck G U X Y = true ↔
      ∀ (α : V → Type) [∀ v, Nonempty (α v)], Identifiable G α Uᶜ X Y
```

For a finite DAG `G` on `V` (`V : Type*`), a set `U` of latent vertices that have no
parents, and observed, disjoint `X`, `Y`: the Boolean ID check on `(G, U)` is true iff,
for every family of nonempty value types (in effect: finite nonempty, section 1.6), any two
kernel models on `G` with those value types and the same everywhere-positive law of the
observed vertices give the same `P(Y = y | do(X = x))` for every `x`, `y`.

* `→` is `IdAlgo.idCheck_sound` (`IdAlgo.lean:293`), which needs neither `hroot` nor `hXY`.
* `←`: if the check is false there is a hedge, and two models with value types
  `PM.Val2 U` disagree.

### 2.2 The literature's result

SP06a, Theorem 5 and Corollary 2 (p. 1225); SP08, Theorems 38, 18 and 19 (pp. 1970, 1953);
the definitions quoted in section 1.5 [checked]. TP02 Theorem 3 (p. 571) is the special
case `X` a singleton and `Y = V \ X`: "`P_x(v)` is identifiable if and only if there is no
bidirected path connecting X to any of its children." [checked]

### 2.3 Every difference, and its direction

"Soundness" is the direction *check yes ⇒ identifiable*; "completeness" is *check no ⇒ not
identifiable*. A difference makes a direction **weaker** in Lean when the Lean statement
claims less than the literature's, **stronger** when it claims more.

| # | difference | Lean | literature | soundness | completeness |
|---|---|---|---|---|---|
| D1 | positivity | `P(O = a) ≠ 0` for every `a` [checked] | TP02: `P(v) > 0` [checked]; SP08: assumed (p. 1962, 1967) [checked]; SP06a/b: explicitly *not* assumed, only `P(x \| Pa(X) \ X) > 0` (and `P_x(z) > 0` in SP06b) [checked] | same as TP02, SP08; **weaker** than SP06a/b's wording (fewer pairs of models compared) | same as TP02, SP08; **stronger** than SP06a/b's (the Lean witness is positive, so it is also a witness in SP06's larger class) |
| D2 | value sets | finite, nonempty (section 1.6) [checked] | SP06a: "all variable domains are finite" (p. 1220) [checked]; TP02, SP08: sums over `u` and values, finiteness not stated [checked] | same as SP06a; **weaker** than TP02/SP08 only if those allow countably infinite domains | same: a finite witness is a model in every one of these classes |
| D3 | latent value sets | finite (the `fin` field covers latents) [checked] | as D2; SP06a includes U in "all variable domains" [checked] | as D2; section 2.4 shows that the gap to arbitrary latents closes mathematically [inferred] | unaffected (finite witness) |
| D4 | model class | kernel models on one latent DAG `G`, latents roots, independent (product of root kernels) [checked] | TP02: any `P(u)`, U non-descendants of V [checked]; SP06a: `P(U) = ∏ P(Uᵢ)` [checked]; SP08: same, each `Uᵢ` used by at most two functions [checked] | a latent may have any number of children here (more general than SP08); dependent latents (TP02) need `idCheck_iff_general`, section 3 [inferred]; **weaker** than SP08's class reading in that only one latent DAG is covered, closed by `ADMG.effect_eq_of_proj(_sum)` [checked] | the witness lives on `G`; if a latent of `G` has three or more children, it is not an SP08 model, see attempt 3 [inferred] |
| D5 | the two models share value types | one `α` for both, latents included [checked] | SP06a/SP08 compare any two models inducing G; nothing says their U domains agree [checked] | **weaker** on its face; closed for ID by `ADMG.effect_eq_of_proj_sum` (latent types `β₁`, `β₂` independent) [checked]; also by padding, section 2.5, attempt 4 [inferred] | unaffected |
| D6 | functions vs kernels | stochastic kernels at every vertex [checked] | SP06a/SP08: deterministic `f` of `U ∪ V` [checked]; TP02: kernels `P(vᵢ \| paᵢ, uᵢ)` [checked] | same: a kernel is a function of the parents and a private noise; for interventional laws nothing is lost (`docs/definitions.md`, section 8, "Kernel models") | same |
| D7 | "computable" vs "determined" | equal effect for equal observed law [checked] | SP06a/b: "(uniquely) computable"; TP02: "computed uniquely"; SP08 Def. 2: "uniquely computable", then "all models in M which agree on θ will also agree on φ" [checked] | **weaker** than SP06's wording: Lean's soundness half gives a function of `P`, not an expression; the expression is `DoCalc.docalc_complete` (latents roots) [checked] | same: "not determined" implies "not computable", and SP06a's Lemma 1 proves non-identifiability exactly by two disagreeing models [checked] |
| D8 | the effect | every value `t` of `Y ∪ X` [checked] | `P_x(Y)` / `P_x(y)`: the distribution, i.e. all values [checked] | same | same: one disagreeing value suffices on both sides |
| D9 | what "not identifiable" means | some finite nonempty `α`, here `PM.Val2 U`: observed vertices get `(Fin 1 → ZMod 2) × ZMod 2`, 4 values; latents `|V| + 1` bits [checked: `Hedge/Product.lean:78`, `Hedge/ParityModels.lean:113`] | SP06a/SP08: some models inducing G; their proofs use binary observed variables (SP06a p. 1222, SP08 p. 1968) [checked] | — | **weaker** than the literature's *proofs*: Lean does not show non-identifiability with binary observed variables, nor for every value-set family with at least two values; the same as the literature's *definitions*, which quantify over all models |
| D10 | `X`, `Y` | observed, disjoint, latents roots (`hroot`) [checked] | SP06a Def. 2: `Y ∩ X = ∅` [checked]; latents are exogenous in all four [checked] | same | `hroot` matches TP02's "no U variable is a descendant of any V variable" only partly: TP02 lets latents have latent parents, see section 3 [inferred] |
| D11 | the graph | input is a latent DAG with `U`, not a diagram | input is the diagram (ADMG) | the check depends on the diagram only (`ADMG.idCheck_eq_of_proj`, same latent set) [checked] | as D4 |

### 2.4 Owner's point (b): finite latents in the soundness direction

**What the sources say** [checked]. SP06a assumes finite domains for all variables, U
included (p. 1220). TP02 writes `P(v) = Σ_u ∏ P(vᵢ | paᵢ, uᵢ) P(u)` (p. 568), and SP08
`P(γ) = Σ_{u | u ⊨ γ} P(u)` (p. 1944): sums, so discrete latents. No source claims the
results for continuous latents. **So the premise of point (b), that "the literature's
soundness holds for arbitrary latent distributions, continuous ones included", is not
supported by these four texts.** It is true as mathematics (below), and it is how the
results are usually understood, but the papers do not state or prove it.

**Which direction is affected** [inferred]. Only soundness. Completeness needs one
counterexample, and Lean's is finite and positive, so it is a counterexample in every class
named above, the continuous ones included.

**Does the soundness proof extend?** [inferred, not proved in Lean] Yes, by a reduction
rather than by redoing the proof. Sketch, for root latents and finite observed value sets:

1. The observed law and every interventional law of observed variables have the form
   `Σ_{v} ∏_{w observed, no latent parent} k_w(…) · ∏_{u latent} E_u[ ∏_{c child of u} k_c(v_c | pa_c, u) ]`,
   since the latents are independent roots. For each latent `u`, only finitely many numbers
   matter: the expectations `m_u = E[ψ_u(u)]`, where `ψ_u(u)` is the vector of all
   products, over children `c` of `u`, of kernel entries `k_c(v_c | pa_c, u)` at the
   finitely many observed arguments.
2. `ψ_u` takes values in a compact set `K ⊆ ℝ^d`, `d` finite (the kernels live in products
   of simplices). The mean `m_u` lies in the closed convex hull of `ψ_u(K)`, which is the
   convex hull since `K` is compact and `d` finite; by Carathéodory it is a convex
   combination of at most `d + 1` points of `ψ_u(K)`.
3. Replace `u` by a finite latent taking those `d + 1` values (each value *is* a tuple of
   children's kernels) with those weights. Every observed and interventional law is
   unchanged, simultaneously for all `x`.
4. Two models with arbitrary latents and the same positive observed law become two finite
   models with the same laws; pad their latent types to a common finite type (attempt 4);
   `IdAlgo.idCheck_sound` gives equal effects; so the original effects are equal.

For latents with parents, `exo` (section 3) first makes them roots. **Cost**: the library
has no measure-theoretic models, so the class of models with general latents would have to
be defined (Mathlib `ProbabilityTheory.Kernel`, with measurability of the kernels in `u`),
with its interventions and observed laws, and proved to have the form of step 1. Step 2
uses Mathlib's `Convex.integral_mem` (`Analysis/Convex/Integral.lean:57`, closed convex
sets) and `eq_pos_convex_span_of_mem_convexHull` (`Analysis/Convex/Caratheodory.lean:162`).
A rough estimate is 1 000 to 2 500 lines, most of it the new model class; no part of the
existing proofs would change. This estimate has not been tested.

### 2.5 Attempts at a counterexample to the intended reading

**Attempt 1: a model SP06 admits and Lean excludes (non-positive).** [checked by hand and by
computation; the reading of SP06a is inferred] The front door: `X → Z → Y`, a latent `U`
with `U → X`, `U → Y`. ID identifies `P_x(y)` here (the front-door formula). All variables
binary, `U` a fair coin, `X = U`, `Z = X`, and

* `M¹`: `Y = U`;  `M²`: `Y = Z`.

Both give `P(X, Z, Y) = ½` at `(0,0,0)` and at `(1,1,1)`, so `P¹(V) = P²(V)`; `X` has no
observed parent and `P(X = 0) = ½ > 0`, so SP06a's Lemma 1 condition
`P¹(x | Pa(X)_G \ X) > 0` holds. But `P¹_{x=0}(Y = 0) = ½` and `P²_{x=0}(Y = 0) = 1`.
Whether both models "induce G" depends on SP06a's "possibly uses" (p. 1220): `f_Y(z, u) = u`
in `M¹` is a function of `Z` and `U` that does not depend on `Z`. Under that reading,
SP06a's Lemma 1 says `P_x(y)` is not identifiable in the front-door graph, while ID returns
an expression. The expression is undefined for this `P`: the front-door formula needs
`P(y | x′ = 1, z = 0)`, and `P(X = 1, Z = 0) = 0`. So SP06a's Theorem 5 ("Whenever ID
returns an expression for `P_x(y)`, it is correct") has to be read as "correct where it is
defined", and its Definition 2 without positivity does not give the identifiability that
ID's answer suggests.
*Outcome:* no counterexample to the Lean theorem, which excludes such models. It shows
that the positivity hypothesis is not decoration: dropping it from `Identifiable` would
make `idCheck_iff`'s soundness half false on the front door. This is a reading of SP06a's
definitions, not a claim of an error in SP06a.

**Attempt 2: continuous latents (literature in the wide sense admits, Lean excludes).**
[inferred] Look for two models with a continuous latent, the same positive observed law,
and different effects, on a graph where the check says yes. The reduction of section 2.4
maps any such pair to a finite pair with the same observed and interventional laws, which
`idCheck_sound` forbids. *Outcome:* fails; no such pair exists, if the sketch is right.

**Attempt 3: a latent with three children (Lean admits, SP08's class excludes).**
[inferred] Let `U` be a root latent with children `A, B, C`. SP08 (p. 1944) allows each
`Uᵢ` in at most two functions, so a model with such a `U` is not an SP08 model, though its
diagram (`A ↔ B`, `B ↔ C`, `A ↔ C`) is an SP08 diagram. For soundness this only enlarges
Lean's class. For completeness: if the check says no on `G`, the Lean witness may use that
`U`, and is then not an SP08 model. But apply `idCheck_iff` to the latent DAG `G′` with one
root latent per bidirected arc of the diagram (each with two children): its check says no
too, since the check depends on the diagram only. For `G′` this is
`ADMG.idCheck_eq_of_proj` only after both graphs are put on one vertex type with one latent
set; the lift of `ADMG/DiagramUnion.lean` does this inside `effect_eq_of_proj_sum`, but
there is no stand-alone theorem "same diagram, different latents ⇒ same check answer"
[checked: no such theorem among those of `ADMG/DiagramUnion.lean`]. The witness on `G′` is
an SP08 model. *Outcome:* fails as a counterexample; completeness in SP08's class follows,
with one step (equal check answers across latent sets) that is argued, not stated in Lean.

**Attempt 4: two models with different latent value sets (literature admits, Lean
compares only equal ones).** [inferred] Let `M¹` have latent types `A`, `M²` latent types
`B`. Give both latents the type `A ⊕ B`: `M¹`'s latent kernel puts no mass on `B`, its
children's kernels at values in `B` are arbitrary; similarly for `M²`. Observed and
interventional laws are unchanged, positivity concerns observed vertices only. Now both
models have one value family. *Outcome:* fails; D5 costs nothing. For ID this is also a
theorem, `ADMG.effect_eq_of_proj_sum` [checked].

**Attempt 5: a Lean model the literature excludes, used in a Lean "not identifiable".**
[checked] Lean's witnesses are kernel models with root latents, finite, positive observed
law. Each is a model in TP02's class (kernels with latent parents), in SP06a's (a kernel is
a function plus a private finite noise), and in SP08's when every latent has at most two
children (attempt 3). *Outcome:* nothing found.

**Attempt 6: binary values.** [checked that Lean says nothing; the rest inferred] Is there
a graph where the check says no but every pair of models with *binary observed* variables
and equal positive observed law agree? SP06a and SP08 construct binary counterexamples for
every hedge (SP06a p. 1222–1223, SP08 pp. 1968–1969), so the literature says no. Lean's
witness has 4-valued observed variables, so Lean does not exclude it. *Outcome:* not a
counterexample to Lean, but a place where Lean's completeness is weaker than the
literature's proofs (D9).

---

## 3. `ADMG.idCheck_iff_general`

### 3.1 The statement [checked]

`ADMG/Complete.lean:562`:

```lean
theorem idCheck_iff_general (G : DAG V) (U X Y : Finset V) (hXO : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ)
    (hXY : ∀ y ∈ Y, y ∉ X) :
    idCheck G U X Y = true ↔
      ∀ (α : V → Type) [∀ v, Nonempty (α v)], Identifiable G α Uᶜ X Y
```

with `V : Type` (not `Type*`). It is `idCheck_iff` without `hroot`: latents may have
parents, latent or observed. Soundness is `idCheck_sound` as before; completeness goes
through `exo G U` (`ADMG/Projection.lean:75`), where it applies `Hedge.idCheck_iff`, and
carries the counterexample back with value types `embedTypes G U α`
(`ADMG/Embed.lean:138`): the value of a vertex is a tuple of values of the vertices it
carries.

### 3.2 Differences from section 2

Everything in section 2.3 holds, with these changes:

| # | difference | soundness | completeness |
|---|---|---|---|
| G1 | latents may have parents, also observed parents [checked] | **stronger** than `idCheck_iff`: covers TP02's latents with latent parents, and models that no source admits (a latent child of an observed vertex; TP02 p. 568 excludes it, SP06a/SP08 latents are exogenous) [checked] | the witness's observed value sets are `embedTypes`, larger than `Val2`'s; still finite and positive [checked]; D9 holds a fortiori |
| G2 | `V : Type` [checked] | no loss: any finite vertex set can be renamed into `Type` [inferred] | same |
| G3 | TP02's arbitrary joint `P(u)` [inferred] | a joint `P(u)` on finitely many finite latents is the law of a latent DAG on `U` (chain rule, a complete DAG on `U`); its paths through latents then connect children of different latents, which is what TP02's "divergent path ... going strictly through elements of U" (p. 569) records. TP02 does not say whether `P(u)` must factor along `G_VU`; if not, two latents that are dependent with no path between them in `G_VU` give confounding that TP02's G does not show. Lean, like SP08, has no such case | same |

**Attempts.** Attempts 1–6 of section 2.5 carry over. One more:

**Attempt 7: a latent with an observed parent.** [inferred] `X → L → Y` with `L` latent,
so `L` has the observed parent `X`. In Lean this is allowed, and the projection makes
`X → Y` (a directed edge through a latent). The literature's diagram would have a directed
edge `X → Y`; the models differ (Lean's has a hidden mediator), but their observed and
interventional laws on observed variables are those of a model on the diagram (latent
projection, `ADMG.projLit_eq`, `docs/definitions.md` section 6). *Outcome:* no
counterexample; the extra generality is real but consistent.

---

## 4. `Ctf.idcStarM_sound`

### 4.1 The definitions, read literally [checked]

`Ctf/Model.lean:72`: an `SCM G α` is a family `resp v : PMF (Resp G α v)` of laws on
*response functions* `PaVal G α v → α v`, one per vertex, latents included, independent
across vertices. A unit is a `Profile` (one response function per vertex) with weight
`∏ v, resp v (r v)`. `eval r x v` is the potential response of `v` under the intervention
`x` (by rank recursion). `prob M γ = Σ' r, if Holds r γ then weight M r else 0`: the
probability that all events of `γ`, each in its own world, hold in the same unit. This is
SP08's `P(γ) = Σ_{u | u ⊨ γ} P(u)` (p. 1944), with the unit `r` in the place of `u`. The
`SCM` structure has no `Fintype` field; the instances are hypotheses of the definitions
that need them.

`Ctf/Query.lean:49–98`: a query is a list of symbolic events `SAtom` (vertex, symbolic
subscript, label in `ℕ`); an `Interp q α` maps labels to values, injectively at each vertex
on the labels the query uses. `SQuery.Observed U q`: events on observed vertices,
subscripts setting no latent. `AgreeStar U M₁ M₂`: for every `X ⊆ Uᶜ` and every `x`, the
same law of the observed vertices under `do(X = x)` (via `toCM`, the kernel model).

`Ctf/Idc.lean:143`:

```lean
def CtfIdentifiableCond (G : DAG V) (U : Finset V) (β : V → Type) [∀ v, Fintype (β v)]
    [∀ v, DecidableEq (β v)] (γ δ : SQuery V) : Prop :=
  ∀ ι : Interp (γ ++ δ) β, ∀ M₁ M₂ : SCM G β, AgreeStar U M₁ M₂ →
    (∀ a, M₁.toCM.marginal Uᶜ a ≠ 0) →
    prob M₁ (δ.instF ι.val) ≠ 0 → prob M₂ (δ.instF ι.val) ≠ 0 →
    prob M₁ ((γ ++ δ).instF ι.val) / prob M₁ (δ.instF ι.val) =
      prob M₂ ((γ ++ δ).instF ι.val) / prob M₂ (δ.instF ι.val)
```

Read literally: for every interpretation of the labels, any two structural models on the
same latent DAG with the same value types `β`, that agree on `P*` and whose observed law
(without intervention) is positive everywhere, and that both give `δ` nonzero probability,
give the same ratio `P(γ ∧ δ) / P(δ)` (in `[0, ∞]`, but both terms are finite and the
denominators nonzero).

`Ctf/IdcMerged.lean:499`:

```lean
theorem idcStarM_sound {γ δ : SQuery V} (hq : (γ ++ δ).Observed U)
    (h : idcStarM G U γ δ = true) (β : V → Type) [∀ v, Fintype (β v)]
    [∀ v, DecidableEq (β v)] : CtfIdentifiableCond G U β γ δ
```

with the section hypothesis `hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u` (`include hroot in`). So:
latents roots, the query observed; if `idcStarM` says yes, then `P(γ | δ)` is identifiable
from `P*` for every finite `β`. `idcStarM_sound_exo` (`:580`) drops `hroot` by running the
check on `exo G U`.

### 4.2 The literature [checked]

SP08, p. 1956: "the set of all experiments is denoted as `P*`, and is formally defined as
`{P_x | x is any set of values of X ⊆ V}`. The question that we ask in this section, then,
is whether it is possible to identify a query `P(γ | δ)`, where γ, δ are conjunctions of
counterfactual events (with δ possibly empty), from the graph G and the set of all
experiments `P*`." Identifiability is Definition 2 (p. 1945) with `θ = P*`. Theorem 26
(soundness), p. 1963: "if IDC\* does not output FAIL, the expression it returns is equal to
`P(γ | δ)` in a given causal graph, if that expression is defined, and UNDEFINED otherwise."
Positivity: p. 1962, "IDC did not have an equivalent line, since we can assume `P(v)` is
positive. The problem with counterfactual distributions is there is no simple way to prevent
non-positive distributions spanning multiple worlds from arising, even if the original
`P(v)` was positive"; p. 1967, "distributions which span multiple hypothetical worlds [...]
may be non-positive by definition."

### 4.3 Every difference, and its direction

`idcStarM_sound` has no completeness half, so the completeness column says what a
completeness statement would have to face.

| # | difference | Lean | literature | soundness | completeness (not claimed) |
|---|---|---|---|---|---|
| C1 | the procedure | `idcStarM`: line 4 without merging, the merge step M, exact line 5 [checked: `docs/reviewers-guide.md`, `docs/terminology.md` section 4] | SP08's IDC\* (Fig. 12) | the theorem says nothing about the printed IDC\*'s soundness | `idcStarM_exact` needs `¬ Residual` and `zeroQ = false`; conjecture R_M is open [checked] |
| C2 | positivity | the observed law `P(v)` of `M₁`, at every point [checked] | SP08: "we can assume `P(v)` is positive" (p. 1962) [checked] | same; `M₂`'s positivity follows from `AgreeStar` with `X = ∅` [inferred] | a witness must have positive `P(v)`; the multi-world law may be non-positive, as SP08 says |
| C3 | `P*` | `AgreeStar`: every `X ⊆ Uᶜ`, every `x`, the law of all observed vertices [checked] | `{P_x}` for every `X ⊆ V` (p. 1956) [checked] | same | same |
| C4 | conditioning on `δ` | compared only when `P¹(δ)` and `P²(δ)` are both nonzero [checked] | Theorem 26: "if that expression is defined, and UNDEFINED otherwise" [checked] | same, reading "defined" per model; `P(δ)` itself need not be determined by `P*` (reading (V), `docs/design-phase4b.md`) [checked] | a witness must give `δ` positive probability in both models |
| C5 | values | symbolic labels with an injective interpretation, for every finite `β` [checked] | concrete values `y`, `x` [checked] | same: a concrete query fixes which values are equal, i.e. a label pattern; where `β` is too small for the pattern there is no interpretation and the statement is vacuous, as the concrete query does not exist [inferred] | "not identifiable" would mean "for some finite `β`" (`docs/reviewers-guide.md`, "The question") |
| C6 | the class | `SCM`s on *one* latent DAG `G`, latents roots, response laws independent across vertices, the *same* `β` for both models, latents included [checked] | models inducing the diagram, `P(u) = ∏ P(uᵢ)`, each `Uᵢ` used by at most two functions (p. 1944) [checked] | **weaker** on its face; there is no counterpart of `effect_eq_of_proj(_sum)` for counterfactuals [checked]; closed for SP08's class by attempt C-a [inferred] | a witness on a latent DAG with a three-child latent is not an SP08 model (as attempt 3 of section 2.5) [inferred] |
| C7 | latent value sets | finite: the `Fintype` instances are hypotheses, so nothing is stated for infinite `β` [checked] | sums over `u` (p. 1944); finiteness not stated [checked] | as D3; section 4.4 | unaffected |
| C8 | mechanisms | response-function form [checked] | Def. 1: functions `f` of `U ∪ V`, U shared (p. 1943) [checked] | same for finite noise: `NoiseSCM.prob_eq` (`Ctf/Noise.lean:131`) gives a model with finite private noises the same `prob` as its response form [checked]; shared U become latent vertices [inferred] | same |
| C9 | output | yes or no [checked] | an expression [checked] | **weaker**: `idcStarM` gives no expression (`docs/reviewers-guide.md`, "The two procedures") [checked] | — |

### 4.4 Point (b) for counterfactuals [inferred]

The reduction of section 2.4 carries over. With root latents, `P(γ)` is
`E_u[ Σ_{r restricted} ∏_v ρ_v(r_v | u) · 1{γ holds} ]`, where `r_v(·, u)` is the response
function of `v` with its latent arguments fixed at `u` (a finite object, since the observed
value sets are finite), and `ρ_v(· | u)` its law; given `u`, these laws are independent
across `v`. So `P(γ)`, and every member of `P*`, is a polynomial in finitely many moments
of each latent, and Carathéodory gives a finite latent with the same moments. The cost adds
the counterfactual semantics of the general model class to the estimate of section 2.4.

### 4.5 Attempts at a counterexample

**Attempt C-a: SP08's class with two U's on the same pair, or a U on one vertex only.**
[inferred] Group SP08's `Uᵢ` by the set of functions that use them (one or two). Those used
by one function become part of that vertex's private noise; those used by the same pair
become one latent vertex with the product type, a root with two children. Independence is
kept (SP08: `P(u) = ∏ P(uᵢ)`). Every finite SP08 model is then a `NoiseSCM`, hence an
`SCM` (`NoiseSCM.prob_eq`), on the *canonical* latent DAG of the diagram (one root latent
per bidirected arc). Two SP08 models with the same diagram land on the same canonical DAG;
their latent types are padded to a common type as in attempt 4 of section 2.5 (the response
functions of the children at the unused latent values are arbitrary; `prob` and `P*` do not
change). So `idcStarM_sound` applied to the canonical latent DAG gives SP08's soundness
claim for `idcStarM`, for finite models. *Outcome:* no counterexample; but the steps are
argued here, not proved, and they must use the canonical DAG: `idcStarM`'s answer on a
latent DAG with a three-child latent is not proved to equal its answer on the canonical
DAG.

**Attempt C-b: a pair agreeing on `P*` where `P(δ)` differs.** [inferred] Lean then compares
the ratios only if both `P(δ)` are nonzero, and says nothing if one is zero. SP08's
"UNDEFINED otherwise" gives no more. *Outcome:* no difference.

**Attempt C-c: non-positive `P(v)`.** [inferred] SP08 assumes `P(v)` positive (p. 1962), so
the front-door effect of attempt 1 does not arise in SP08's setting; Lean requires the same.
*Outcome:* no difference.

---

## 5. The owner's four points, answered

**(a) The quantifier over value types.** Confirmed, and stated precisely in section 1.6:
for infinite `α v` there are no models (`isEmpty_fintype`), `Identifiable` holds
vacuously, and `idCheck_iff` (and `idCheck_iff_general`) is equivalent to the statement
with `∀ α` restricted to finite nonempty value types. [checked]

**(b) Finite latents.** Confirmed that `Fintype` covers latent vertices, and that this
restricts only the soundness direction; completeness is unaffected, since the witness is
finite (section 2.4). **Not confirmed:** that the literature's soundness holds for
arbitrary, continuous latent distributions. SP06a assumes all domains finite, latents
included (p. 1220); TP02 and SP08 use sums over `u`; none treats continuous latents. So on
this point Lean's soundness equals SP06a's and is narrower than TP02's and SP08's only if
those allow countably infinite latents. The soundness proof extends to arbitrary latents by
a Carathéodory reduction to finite latents, without changing the existing proofs; the cost
is mainly a new measure-theoretic model class, estimated at 1 000 to 2 500 lines (untested).
[sources checked; extension inferred]

**(c) Instances in each model.** Harmless: `Fintype.subsingleton`
(`Mathlib/Data/Fintype/Defs.lean:258`) and `Subsingleton (DecidableEq α)` by
`Pi.instSubsingleton` with `instSubsingletonDecidable`; the statements compare only `PMF`s,
whose types do not mention the instances. [checked]

**(d) Positivity.** The condition `∀ a, M₁.marginal O a ≠ 0` is exactly `P(v) > 0` at
every point of the product of the observed value sets, as in TP02 Definition 1 (p. 569:
"`P^{M1}(v) = P^{M2}(v) > 0`") and as SP08 assumes (p. 1962, p. 1967). It is **not** what
Shpitser and Pearl (2006) assume: both SP06a (p. 1220) and SP06b (p. 2) say they do *not*
assume `P(V)` positive, and require only `P(x | Pa(X)_G \ X) > 0` (and `P_x(z) > 0` in
SP06b). So against SP06 the Lean condition **is stronger**: it restricts the models
compared, which weakens Lean's soundness half relative to SP06's wording and leaves the
completeness half at least as strong. Attempt 1 (section 2.5) shows the stronger condition
is needed: without positivity, SP06a's own Definition 2 and Lemma 1 make the front-door
effect non-identifiable. [checked; the reading of attempt 1 inferred]

## 6. What this unit did not do

* It did not check Pearl's *Causality* (2000) or Pearl (2009), which the sheet
  `docs/definitions.md` cites for the general definition; only the four sources above.
* No Lean was written. The extension to infinite latents (sections 2.4, 4.4), the equal
  check answer across latent sets (attempt 3), and the reduction of SP08 models to the
  canonical latent DAG (attempt C-a) are arguments, not theorems.
* The front-door computation of attempt 1 is a hand computation, repeated by a throwaway
  script; it is small enough to check by hand from the table of four lines given there.
