/-
**Start here.** The main results of PearlDoCalculus in one file, for a reviewer.

Each theorem below restates a result of the library in full, and its proof is the library
theorem itself, so a statement here cannot be stronger than what the library proves. The
comment above each says it in the terms of Shpitser and Pearl, "Complete Identification
Methods for the Causal Hierarchy" (JMLR 9, 2008; "SP08"). At the end, `#print axioms` lists
the axioms of each: `propext`, `Classical.choice` and `Quot.sound`, Lean's three standard ones.

  lake exe cache get && lake build             -- builds this file too
  lake env lean verification/Headline.lean     -- prints the axioms

What the words mean is fixed by the definitions, which Lean cannot judge:
`docs/definitions.md` sets each beside its source. What is checked by computation, searched or
conjectured, and not proved, is in `docs/reviewers-guide.md`.

`DAG V` is a finite causal diagram, `U` its set of latent variables, `Uᶜ` the observed ones.
"Identifiable" compares only models with a positive observed law, and the theorems on ID, IDC,
ID* and IDC* ask for it for every choice of finite value sets.
-/
import PearlDoCalculus

namespace Headline

open PearlDoCalculus DAG DAG.CausalModel DoCalculus

/-! ## Observational and interventional distributions

In the first four, the models range over all value sets of bit vectors. The direction from the
graph to the models holds for all finite value sets (`SetSound.dsep_sound_set`, `DoCalculus.rule1`,
`DoCalculus.rule2`, `Rule3Flag.rule3_general`). -/

section Graphs

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- d-separation is sound and complete for conditional independence. -/
theorem dsep_sound_and_complete (G : DAG V) (Z X Y : Finset V)
    (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) (hXY : Disjoint X Y) :
    SetSound.DSeparatedSet G Z X Y ↔
      ∀ (k : ℕ) (M : G.CausalModel (fun _ => Fin (k + 1) → Bool)), CondIndep M X Y Z :=
  Completeness.dsepSet_iff G Z X Y hXZ hYZ hXY

/-- Rule 1 of the do-calculus holds in every model exactly when its graphical condition holds. -/
theorem rule1_exact (G : DAG V) (X W Y Z : Finset V)
    (hY : Disjoint Y (X ∪ W)) (hZ : Disjoint Z (X ∪ W)) (hYZ : Disjoint Y Z) :
    SetSound.DSeparatedSet (cutIn G X) (X ∪ W) Y Z ↔
      ∀ (k : ℕ) (M : G.CausalModel (fun _ => Fin (k + 1) → Bool))
        (x : Assignment (α := fun _ : V => Fin (k + 1) → Bool) X),
        CondIndep (doModel M X x) Y Z (X ∪ W) :=
  Completeness.rule1_iff_set G X W Y Z hY hZ hYZ

/-- Rule 2 of the do-calculus holds in every model exactly when its graphical condition holds. -/
theorem rule2_exact (G : DAG V) (X W Y Z : Finset V)
    (hY : Disjoint Y (X ∪ W)) (hZ : Disjoint Z (X ∪ W)) (hYZ : Disjoint Y Z) :
    SetSound.DSeparatedSet (cutOut (cutIn G X) Z) (X ∪ W) Y Z ↔
      ∀ (k : ℕ) (M : G.CausalModel (fun _ => Fin (k + 1) → Bool))
        (x : Assignment (α := fun _ : V => Fin (k + 1) → Bool) X)
        (z₀ : Assignment (α := fun _ : V => Fin (k + 1) → Bool) Z)
        (t : Assignment (α := fun _ : V => Fin (k + 1) → Bool) (Y ∪ Z ∪ (X ∪ W))),
        t.restrict (show Z ⊆ Y ∪ Z ∪ (X ∪ W) by
          intro v hv; simp only [Finset.mem_union]; tauto) = z₀ →
        (doModel M X x).marginal (Y ∪ Z ∪ (X ∪ W)) t *
          (doModel (doModel M X x) Z z₀).marginal (X ∪ W)
            (t.restrict (show X ∪ W ⊆ Y ∪ Z ∪ (X ∪ W) by
              intro v hv; simp only [Finset.mem_union] at hv ⊢; tauto)) =
        (doModel (doModel M X x) Z z₀).marginal (Y ∪ (X ∪ W))
            (t.restrict (show Y ∪ (X ∪ W) ⊆ Y ∪ Z ∪ (X ∪ W) by
              intro v hv; simp only [Finset.mem_union] at hv ⊢; tauto)) *
          (doModel M X x).marginal (Z ∪ (X ∪ W))
            (t.restrict (show Z ∪ (X ∪ W) ⊆ Y ∪ Z ∪ (X ∪ W) by
              intro v hv; simp only [Finset.mem_union] at hv ⊢; tauto)) :=
  Completeness.rule2_iff_set G X W Y Z hY hZ hYZ

/-- Rule 3 of the do-calculus holds in every model exactly when its graphical condition holds. -/
theorem rule3_exact (G : DAG V) (X W Y Z : Finset V)
    (hY : Disjoint Y (X ∪ W)) (hZ : Disjoint Z (X ∪ W)) (hYZ : Disjoint Y Z) :
    SetSound.DSeparatedSet (cutIn (cutIn G X) (Rule3.Z2 (cutIn G X) Z W)) (X ∪ W) Y Z ↔
      ∀ (k : ℕ) (M : G.CausalModel (fun _ : V => Fin (k + 1) → Bool))
        (x : Assignment (α := fun _ : V => Fin (k + 1) → Bool) X)
        (t : Assignment (α := fun _ : V => Fin (k + 1) → Bool) (Y ∪ Z ∪ (X ∪ W))),
        (doModel (doModel M X x) Z (t.restrict (show Z ⊆ Y ∪ Z ∪ (X ∪ W) by
            intro v hv; simp only [Finset.mem_union]; tauto))).marginal (Y ∪ (X ∪ W))
            (t.restrict (show Y ∪ (X ∪ W) ⊆ Y ∪ Z ∪ (X ∪ W) by
              intro v hv; simp only [Finset.mem_union] at hv ⊢; tauto)) *
          (doModel M X x).marginal (X ∪ W)
            (t.restrict (show X ∪ W ⊆ Y ∪ Z ∪ (X ∪ W) by
              intro v hv; simp only [Finset.mem_union] at hv ⊢; tauto)) =
        (doModel M X x).marginal (Y ∪ (X ∪ W))
            (t.restrict (show Y ∪ (X ∪ W) ⊆ Y ∪ Z ∪ (X ∪ W) by
              intro v hv; simp only [Finset.mem_union] at hv ⊢; tauto)) *
          (doModel (doModel M X x) Z (t.restrict (show Z ⊆ Y ∪ Z ∪ (X ∪ W) by
            intro v hv; simp only [Finset.mem_union]; tauto))).marginal (X ∪ W)
            (t.restrict (show X ∪ W ⊆ Y ∪ Z ∪ (X ∪ W) by
              intro v hv; simp only [Finset.mem_union] at hv ⊢; tauto)) :=
  Completeness.rule3_iff_set G X W Y Z hY hZ hYZ

end Graphs

section Adjustment

open Adjustment Rule3Flag

variable {V : Type*} [DecidableEq V] [Fintype V] {G : DAG V}

/-- The back-door adjustment formula holds under Pearl's back-door criterion. -/
theorem backdoor_formula {α : V → Type*} (M : G.CausalModel α)
    (X Y Z : Finset V)
    (hYX : Disjoint Y X) (hZX : Disjoint Z X) (hYZ : Disjoint Y Z)
    (hcrit : BackdoorCriterion G X Y Z)
    (t : Assignment (α := α) (Y ∪ X ∪ Z))
    (hpos : ∀ z : Assignment (α := α) Z,
      M.marginal (X ∪ Z) ((setZ Z (Y ∪ X ∪ Z) t z).restrict (show X ∪ Z ⊆ Y ∪ X ∪ Z by
        intro v hv; simp only [Finset.mem_union] at hv ⊢; tauto)) ≠ 0) :
    (doModel M X (t.restrict (show X ⊆ Y ∪ X ∪ Z by
        intro v hv; simp only [Finset.mem_union]; tauto))).marginal Y
        (t.restrict (show Y ⊆ Y ∪ X ∪ Z by
          intro v hv; simp only [Finset.mem_union]; tauto)) =
      ∑' z : Assignment (α := α) Z,
        M.marginal (Y ∪ X ∪ Z) (setZ Z (Y ∪ X ∪ Z) t z) *
          M.marginal Z ((setZ Z (Y ∪ X ∪ Z) t z).restrict (show Z ⊆ Y ∪ X ∪ Z by
            intro v hv; simp only [Finset.mem_union]; tauto)) /
          M.marginal (X ∪ Z) ((setZ Z (Y ∪ X ∪ Z) t z).restrict
            (show X ∪ Z ⊆ Y ∪ X ∪ Z by
              intro v hv; simp only [Finset.mem_union] at hv ⊢; tauto)) :=
  Adjustment.backdoor_adjustment_criterion M X Y Z hYX hZX hYZ hcrit t hpos

/-- The front-door adjustment formula holds under Pearl's front-door criterion. -/
theorem frontdoor_formula {α : V → Type*} (M : G.CausalModel α)
    (X Y Z : Finset V)
    (hZX : Disjoint Z X) (hYX : Disjoint Y X) (hYZ : Disjoint Y Z)
    (hc : FrontdoorCriterion G X Y Z)
    (t : Assignment (α := α) (Y ∪ X ∪ Z))
    (hx : M.marginal X (t.restrict (show X ⊆ Y ∪ X ∪ Z by
        intro v hv; simp only [Finset.mem_union]; tauto)) ≠ 0)
    (hpos : ∀ (z : Assignment (α := α) Z) (x' : Assignment (α := α) X),
      M.marginal (Z ∪ X)
        ((setZ X (Y ∪ Z ∪ X) ((setZ Z (Y ∪ X ∪ Z) t z).restrict
            (show Y ∪ Z ∪ X ⊆ Y ∪ X ∪ Z by
              intro v hv; simp only [Finset.mem_union] at hv ⊢; tauto)) x').restrict
          (show Z ∪ X ⊆ Y ∪ Z ∪ X by
            intro v hv; simp only [Finset.mem_union] at hv ⊢; tauto)) ≠ 0) :
    (doModel M X (t.restrict (show X ⊆ Y ∪ X ∪ Z by
        intro v hv; simp only [Finset.mem_union]; tauto))).marginal Y
        (t.restrict (show Y ⊆ Y ∪ X ∪ Z by
          intro v hv; simp only [Finset.mem_union]; tauto)) =
    ∑' z : Assignment (α := α) Z,
      M.marginal (Z ∪ X) ((setZ Z (Y ∪ X ∪ Z) t z).restrict (show Z ∪ X ⊆ Y ∪ X ∪ Z by
          intro v hv; simp only [Finset.mem_union] at hv ⊢; tauto)) /
        M.marginal X (t.restrict (show X ⊆ Y ∪ X ∪ Z by
          intro v hv; simp only [Finset.mem_union]; tauto)) *
      ∑' x' : Assignment (α := α) X,
        M.marginal (Y ∪ Z ∪ X) (setZ X (Y ∪ Z ∪ X) ((setZ Z (Y ∪ X ∪ Z) t z).restrict
            (show Y ∪ Z ∪ X ⊆ Y ∪ X ∪ Z by
              intro v hv; simp only [Finset.mem_union] at hv ⊢; tauto)) x') *
          M.marginal X ((setZ X (Y ∪ Z ∪ X) ((setZ Z (Y ∪ X ∪ Z) t z).restrict
            (show Y ∪ Z ∪ X ⊆ Y ∪ X ∪ Z by
              intro v hv; simp only [Finset.mem_union] at hv ⊢; tauto)) x').restrict
            (show X ⊆ Y ∪ Z ∪ X by intro v hv; simp only [Finset.mem_union]; tauto)) /
          M.marginal (Z ∪ X) ((setZ X (Y ∪ Z ∪ X) ((setZ Z (Y ∪ X ∪ Z) t z).restrict
            (show Y ∪ Z ∪ X ⊆ Y ∪ X ∪ Z by
              intro v hv; simp only [Finset.mem_union] at hv ⊢; tauto)) x').restrict
            (show Z ∪ X ⊆ Y ∪ Z ∪ X by
              intro v hv; simp only [Finset.mem_union] at hv ⊢; tauto)) :=
  Adjustment.frontdoor_adjustment_criterion M X Y Z hZX hYX hYZ hc t hx hpos

end Adjustment

section Identification

open Identification IdAlgo DoCalc

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The ID algorithm is sound and complete for `P_x(y)`; latent variables have no parents. -/
theorem id_sound_and_complete (G : DAG V) (U X Y : Finset V) (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u)
    (hXO : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ) (hXY : ∀ y ∈ Y, y ∉ X) :
    idCheck G U X Y = true ↔
      ∀ (α : V → Type) [∀ v, Nonempty (α v)], Identifiable G α Uᶜ X Y :=
  Hedge.idCheck_iff G U X Y hroot hXO hY hXY

/-- The do-calculus is complete for `P_x(y)`: ID succeeds iff identifiable iff derivable. -/
theorem docalc_complete (G : DAG V) (U X Y : Finset V) (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u)
    (hXO : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ) (hXY : ∀ y ∈ Y, y ∉ X) :
    List.TFAE [idCheck G U X Y = true,
      ∀ (α : V → Type) [∀ v, Nonempty (α v)], Identifiable G α Uᶜ X Y,
      ∃ e : Expr V, e.DoFree ∧ e.vars ⊆ Uᶜ ∧ Derives G U (Expr.query Y X) e] :=
  DoCalc.docalc_triangle G U X Y hroot hXO hY hXY

end Identification

section AnyLatents

open Identification IdAlgo

variable {V : Type} [DecidableEq V] [Fintype V]

/-- The ID algorithm is sound and complete for `P_x(y)`; latent variables may have parents. -/
theorem id_sound_and_complete_any_latents (G : DAG V) (U X Y : Finset V) (hXO : X ⊆ Uᶜ)
    (hY : Y ⊆ Uᶜ) (hXY : ∀ y ∈ Y, y ∉ X) :
    idCheck G U X Y = true ↔
      ∀ (α : V → Type) [∀ v, Nonempty (α v)], Identifiable G α Uᶜ X Y :=
  ADMG.idCheck_iff_general G U X Y hXO hY hXY

/-- The IDC algorithm is sound and complete for `P_x(y | w)`; latent variables may have parents. -/
theorem idc_sound_and_complete (G : DAG V) (U X Y W : Finset V) (hXO : X ⊆ Uᶜ)
    (hY : Y ⊆ Uᶜ) (hWO : W ⊆ Uᶜ) (hYX : Disjoint Y X) (hYW : Disjoint Y W)
    (hXW : Disjoint X W) :
    Idc.idcCheck G U X Y W = true ↔
      ∀ (α : V → Type) [∀ v, Nonempty (α v)], Idc.IdentifiableCond G α Uᶜ X Y ∅ W :=
  ADMG.idcCheck_iff_general G U X Y W hXO hY hWO hYX hYW hXW

end AnyLatents

section Nested

variable {O : Type*} [DecidableEq O] [Fintype O] {α : O → Type*} {A : ADMG O}

/-- A positive law is nested Markov for an ADMG exactly when it has the nested factorization. -/
theorem nested_markov_iff_factorizes
    (P : PMF (Assignment (α := α) (Finset.univ : Finset O))) (hpos : ∀ x, P x ≠ 0) :
    A.NestedMarkov ⇑P ↔ A.NestedFactorizes ⇑P :=
  ADMG.nestedMarkov_iff_nestedFactorizes P hpos

end Nested

/-! ## Counterfactual queries

`γ` and `δ` are conjunctions of counterfactual events, and identifiable means from `P*`, the set
of all experiments. `ADMG.exo G U` is the diagram with latent variables made parentless.

* In `idcStar_exact`, `hr` excludes the case where ID* fails at line 5 on both `γ′ ∧ δ′` and `δ′`,
  and `hz` the case where `γ′ ∧ δ′` is inconsistent there. No theorem covers these two.
* `idcStar_without_merging_incomplete` is the conjunction of three library theorems. On the diagram
  `V0 → V1 → V2 → V3`, for `P(V3_{v1=0} = 1 | V1_{v0=0} = 0, V2_{v0=0} = 0, V2_{v0=1} = 1)`, the
  procedure fails, ID* fails at line 5 on both parts, and the query is identifiable. -/

section Counterfactuals

open Ctf ADMG

variable {V : Type} [DecidableEq V] [Fintype V]

/-- ID*, with three repairs of the printed text, is sound and complete for `P(γ)`. -/
theorem idStar_sound_and_complete {G : DAG V} {U : Finset V} {q : SQuery V}
    (hq : q.Observed U) :
    (idStar (ADMG.exo G U) U q).isSome = true ↔
      ∀ (β : V → Type) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)],
        CtfIdentifiable G U β q :=
  Ctf.idStar_iff_exo hq

/-- IDC* with merging is sound: if it succeeds, `P(γ | δ)` is identifiable. -/
theorem idcStar_sound {G : DAG V} {U : Finset V} {γ δ : SQuery V}
    (hq : (γ ++ δ).Observed U) (h : idcStarM (exo G U) U γ δ = true)
    (β : V → Type) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)] :
    CtfIdentifiableCond G U β γ δ :=
  Ctf.idcStarM_sound_exo hq h β

/-- If IDC* with merging fails, `P(γ | δ)` is not identifiable, outside two cases (`hr`, `hz`). -/
theorem idcStar_exact {G : DAG V} {U : Finset V} {γ δ : SQuery V}
    (hq : (γ ++ δ).Observed U) (h : idcStarM (exo G U) U γ δ = false)
    (hr : ¬ Residual (exo G U) U (line5PairM (exo G U) U γ δ).1 (line5PairM (exo G U) U γ δ).2)
    (hz : zeroQ (exo G U) U
      ((line5PairM (exo G U) U γ δ).1 ++ (line5PairM (exo G U) U γ δ).2) = false) :
    ∃ (β : V → Type) (_ : ∀ v, Fintype (β v)) (_ : ∀ v, DecidableEq (β v)),
      ¬ CtfIdentifiableCond G U β γ δ :=
  Ctf.idcStarM_exact_exo hq h hr hz

open Examples.RCounter in
/-- IDC* *without* merging is not complete: it fails on an identifiable query. -/
theorem idcStar_without_merging_incomplete :
    idcStarA chain ∅ (gamma 1 3) (delta 0 1 2) = false ∧
    Residual chain ∅ (line5Pair chain ∅ (gamma 1 3) (delta 0 1 2)).1
      (line5Pair chain ∅ (gamma 1 3) (delta 0 1 2)).2 ∧
    IdcAll chain ∅ (gamma 1 3) (delta 0 1 2) :=
  ⟨idcStarA_chain, residual_chain, identifiable_chain⟩

end Counterfactuals

end Headline

/-! ## Axioms -/

#print axioms Headline.dsep_sound_and_complete
#print axioms Headline.rule1_exact
#print axioms Headline.rule2_exact
#print axioms Headline.rule3_exact
#print axioms Headline.backdoor_formula
#print axioms Headline.frontdoor_formula
#print axioms Headline.id_sound_and_complete
#print axioms Headline.docalc_complete
#print axioms Headline.id_sound_and_complete_any_latents
#print axioms Headline.idc_sound_and_complete
#print axioms Headline.nested_markov_iff_factorizes
#print axioms Headline.idStar_sound_and_complete
#print axioms Headline.idcStar_sound
#print axioms Headline.idcStar_exact
#print axioms Headline.idcStar_without_merging_incomplete
