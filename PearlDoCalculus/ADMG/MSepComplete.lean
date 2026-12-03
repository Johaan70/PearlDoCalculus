/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.ADMG.MSep
public import PearlDoCalculus.Completeness

/-!
# Completeness of m-separation

`docs/design-phase2.md`, item 2. The ADMG form of `Completeness.dsepSet_iff`: for pairwise
disjoint sets of observed variables, m-separation in the latent projection holds exactly
when the conditional independence holds in every causal model on `G`
(`msepSet_proj_iff`); the soundness half holds for every choice of value types
(`condIndep_of_msepSet_proj`). For an ADMG given on its own, the models are those of its
canonical DAG (`msepSet_iff`).

The proofs are bookkeeping: A3 (`dsep_iff_msep_proj`), or A2 (`msep_iff_dsep`) for the
canonical DAG, turns m-separation into d-separation of observed vertices in a DAG, path
and walk forms agree (`DAG.dsepPath_iff_dsep`), and `dsepSet_iff` and
`SetSound.dsep_sound_set` do the rest.

**Value types of the countermodels.** They are those of `dsepSet_iff`: every vertex,
latents included, takes values in `Fin (k + 1) → Bool`, with `k` depending on the query.
The theorems do not claim that `Bool` (`k = 0`) suffices.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel

namespace PearlDoCalculus.ADMG

/-! ## The latent projection -/

section proj

variable {V : Type*} [DecidableEq V] [Fintype V]

omit [Fintype V] in
/-- The observed set of a single observed vertex. -/
lemma obsSet_singleton {U : Finset V} {x : V} (hx : x ∉ U) :
    obsSet U {x} = {⟨x, hx⟩} := by
  ext v
  simp [Subtype.ext_iff]

/-- **A3 for sets**: m-separation of observed sets in the projection is d-separation in
`G`. -/
theorem msepSet_proj_iff_dsepSet (G : DAG V) (U Z X Y : Finset V) (hZ : Z ⊆ Uᶜ)
    (hX : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ) :
    (proj G U).MSepSet (obsSet U Z) (obsSet U X) (obsSet U Y) ↔
      SetSound.DSeparatedSet G Z X Y := by
  unfold MSepSet SetSound.DSeparatedSet
  constructor
  · intro h x hx y hy
    have hxU := Finset.mem_compl.mp (hX hx)
    have hyU := Finset.mem_compl.mp (hY hy)
    rw [dsepPath_iff_dsep, dsep_iff_msep_proj hZ hxU hyU]
    exact h ⟨x, hxU⟩ (Finset.mem_subtype.mpr hx) ⟨y, hyU⟩ (Finset.mem_subtype.mpr hy)
  · rintro h ⟨x, hxU⟩ hx ⟨y, hyU⟩ hy
    have := h x (Finset.mem_subtype.mp hx) y (Finset.mem_subtype.mp hy)
    rwa [dsepPath_iff_dsep, dsep_iff_msep_proj hZ hxU hyU] at this

/-- **Completeness of m-separation.** For pairwise disjoint sets of observed variables,
m-separation in the latent projection holds exactly when `X ⊥ Y | Z` holds in every
causal model on `G` with bit vectors as values. -/
theorem msepSet_proj_iff (G : DAG V) (U Z X Y : Finset V) (hZ : Z ⊆ Uᶜ) (hX : X ⊆ Uᶜ)
    (hY : Y ⊆ Uᶜ) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) (hXY : Disjoint X Y) :
    (proj G U).MSepSet (obsSet U Z) (obsSet U X) (obsSet U Y) ↔
      ∀ (k : ℕ) (M : G.CausalModel fun _ => Fin (k + 1) → Bool), M.CondIndep X Y Z := by
  rw [msepSet_proj_iff_dsepSet G U Z X Y hZ hX hY]
  exact Completeness.dsepSet_iff G Z X Y hXZ hYZ hXY

/-- **Soundness of m-separation**, for every choice of value types. -/
theorem condIndep_of_msepSet_proj {α : V → Type*} (G : DAG V) (U Z X Y : Finset V)
    (hZ : Z ⊆ Uᶜ) (hX : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (h : (proj G U).MSepSet (obsSet U Z) (obsSet U X) (obsSet U Y))
    (M : G.CausalModel α) : M.CondIndep X Y Z :=
  SetSound.dsep_sound_set M X Y Z hXZ hYZ ((msepSet_proj_iff_dsepSet G U Z X Y hZ hX hY).mp h)

end proj

/-! ## An ADMG on its own, through its canonical DAG -/

section canon

variable {O : Type*} [DecidableEq O] [Fintype O]

/-- m-separation of single vertices, as sets. -/
lemma msepSet_singleton (A : ADMG O) (Z : Finset O) (x y : O) :
    A.MSepSet Z {x} {y} ↔ A.MSep Z x y := by
  simp [MSepSet]

/-- **A2 for sets**: m-separation in `A` is d-separation in its canonical DAG. -/
theorem msepSet_iff_dsepSet (A : ADMG O) (Z X Y : Finset O) :
    A.MSepSet Z X Y ↔
      SetSound.DSeparatedSet (canon A) (Z.map ⟨Sum.inl, Sum.inl_injective⟩)
        (X.map ⟨Sum.inl, Sum.inl_injective⟩) (Y.map ⟨Sum.inl, Sum.inl_injective⟩) := by
  unfold MSepSet SetSound.DSeparatedSet
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun x _ => forall₂_congr fun y _ => ?_
  rw [dsepPath_iff_dsep, msep_iff_dsep]

/-- **Completeness of m-separation, intrinsic form.** For pairwise disjoint sets of
vertices of an ADMG `A`, m-separation holds exactly when the conditional independence
holds in every causal model on the canonical DAG of `A` (one latent root for each arc)
with bit vectors as values. -/
theorem msepSet_iff (A : ADMG O) (Z X Y : Finset O) (hXZ : Disjoint X Z)
    (hYZ : Disjoint Y Z) (hXY : Disjoint X Y) :
    A.MSepSet Z X Y ↔
      ∀ (k : ℕ) (M : (canon A).CausalModel fun _ => Fin (k + 1) → Bool),
        M.CondIndep (X.map ⟨Sum.inl, Sum.inl_injective⟩) (Y.map ⟨Sum.inl, Sum.inl_injective⟩)
          (Z.map ⟨Sum.inl, Sum.inl_injective⟩) := by
  rw [msepSet_iff_dsepSet]
  exact Completeness.dsepSet_iff _ _ _ _ (Finset.disjoint_map _ |>.mpr hXZ)
    (Finset.disjoint_map _ |>.mpr hYZ) (Finset.disjoint_map _ |>.mpr hXY)

end canon

end PearlDoCalculus.ADMG
