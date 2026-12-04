/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.Names

/-!
# The counterfactual graph (phase 4, unit M6)

SP08's make-cg (Fig. 10), in the form the repaired ID\* needs
(`docs/design-phase4.md`, section 3 and G1):

* the **copies** are the variables of the query (`vars`): the ancestors of its events in
  `G_{X̄}`, observed, each under the intervention *minimized* for it. Removing the redundant
  subscripts is the repair G1 (T22: "redundant subscripts should be removed");
* two copies of one vertex are **merged** when every observed parent takes equal values,
  by a merged node or by a known value (SP08 Lemma 24), iterated from the top (`keyEqN`,
  with as much fuel as there are vertices). The merge is the check's key equality, an
  equivalence when the query is not `0` (`Ctf/Names`), so the nodes are its classes
  (`cgClass`, `cgNodes`);
* a node has a **known value** when it is merged with an event (`cgKnown`);
* a parent fixed by the subscript is not a node (T22: "we simply omit the fixed version");
  the other parents of a copy are copies (`cgPar`);
* make-cg returns INCONSISTENT exactly when the query is `0` (`makeCg_eq_none_iff`).

**Soundness of make-cg** is pointwise. In every unit where the query holds, merged copies
take equal values (`makeCg_merge`, SP08 Lemma 24 in the aggregate), a node with a known
value takes it (`makeCg_known`), and INCONSISTENT means probability `0`
(`prob_eq_zero_of_inconsistent`). Everything is computable; SP08's running example, in
T22's form, is in `Examples/CtfGraph`.

**Main results.** `cgClass`, `cgNodes`, `cgKnown`, `cgPar`, `Cg`, `makeCg`,
`makeCg_eq_none_iff`, `mem_cgClass_self`, `cgClass_eq_iff`, `makeCg_merge`, `makeCg_known`,
`prob_eq_zero_of_inconsistent`.
-/

@[expose] public section

open PearlDoCalculus DAG

namespace PearlDoCalculus.Ctf

variable {V : Type} [DecidableEq V] [Fintype V]

section Defs

variable (G : DAG V) (U : Finset V) (q : SQuery V)

/-- **The node of a copy**: the copies of the same vertex merged with it. -/
def cgClass (k : V × SInterv V) : Finset (V × SInterv V) :=
  (vars G U q).filter fun k' => k'.1 = k.1 ∧ kTop G U q k.1 k.2 k'.2 = true

/-- **The nodes of the counterfactual graph.** -/
def cgNodes : Finset (Finset (V × SInterv V)) := (vars G U q).image (cgClass G U q)

/-- **The known value of a copy**: the value of an event merged with it. -/
def cgKnown (k : V × SInterv V) : Option ℕ :=
  ((qvars G q).map (·.2.2)).find? fun c => cstW G q (kTop G U q) k.1 k.2 c

/-- **The parents of a copy**: its observed parents not fixed by its subscript, each under
the subscript minimized for it. -/
def cgPar (k : V × SInterv V) : Finset (V × SInterv V) :=
  ((G.parents k.1).filter fun P => P ∉ U ∧ k.2 P = none).image fun P => (P, minimize G k.2 P)

end Defs

/-- **A counterfactual graph**: its nodes (classes of copies), the known values and the
parents of the copies. -/
structure Cg (V : Type) where
  /-- The nodes. -/
  nodes : Finset (Finset (V × SInterv V))
  /-- The known value of a copy. -/
  known : V × SInterv V → Option ℕ
  /-- The parents of a copy. -/
  par : V × SInterv V → Finset (V × SInterv V)

/-- **make-cg**: `none` for INCONSISTENT. -/
def makeCg (G : DAG V) (U : Finset V) (q : SQuery V) : Option (Cg V) :=
  if zeroQ G U q = true then none else some ⟨cgNodes G U q, cgKnown G U q, cgPar G U⟩

variable {G : DAG V} {U : Finset V} {q : SQuery V}

theorem makeCg_eq_none_iff : makeCg G U q = none ↔ zeroQ G U q = true := by
  unfold makeCg
  split_ifs with h <;> simp [h]

theorem mem_cgClass {k k' : V × SInterv V} :
    k' ∈ cgClass G U q k ↔ k' ∈ vars G U q ∧ k'.1 = k.1 ∧ kTop G U q k.1 k.2 k'.2 = true := by
  simp [cgClass]

theorem mem_cgClass_self {k : V × SInterv V} (hk : k ∈ vars G U q) : k ∈ cgClass G U q k :=
  mem_cgClass.mpr ⟨hk, rfl, kTop_refl _ _⟩

/-- **Two copies are in one node exactly when they are merged.** -/
theorem cgClass_eq_iff (hz : zeroQ G U q = false) {W : V} {t t' : SInterv V}
    (hk : (W, t) ∈ vars G U q) (hk' : (W, t') ∈ vars G U q) :
    cgClass G U q (W, t) = cgClass G U q (W, t') ↔ kTop G U q W t t' = true := by
  constructor
  · intro h
    have := mem_cgClass_self hk'
    rw [← h] at this
    exact (mem_cgClass.mp this).2.2
  · intro h
    ext k
    simp only [mem_cgClass]
    constructor
    · rintro ⟨h1, h2, h3⟩
      subst h2
      exact ⟨h1, rfl, kTop_trans hz _ _ _ _ (by rw [kTop_symm]; exact h) h3⟩
    · rintro ⟨h1, h2, h3⟩
      subst h2
      exact ⟨h1, rfl, kTop_trans hz _ _ _ _ h h3⟩

theorem mem_cgKnown {k : V × SInterv V} {c : ℕ} (h : cgKnown G U q k = some c) :
    cstW G q (kTop G U q) k.1 k.2 c = true := by
  unfold cgKnown at h
  exact List.find?_some h

section Sound

variable {α : V → Type} (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hq : q.Observed U)
  (ι : Interp q α) (r : Profile G α)

include hroot hq in
/-- **Merged copies take equal values** in every unit where the query holds (SP08
Lemma 24). -/
theorem makeCg_merge (hH : Holds r (q.inst ι)) {k k' : V × SInterv V} (hk : k ∈ vars G U q)
    (hk' : k' ∈ vars G U q) (h : cgClass G U q k = cgClass G U q k') :
    k.1 = k'.1 ∧ eval r (instSub ι.val k.2) k.1 = eval r (instSub ι.val k'.2) k.1 := by
  have hm := mem_cgClass_self hk'
  rw [← h] at hm
  obtain ⟨-, h1, h2⟩ := mem_cgClass.mp hm
  refine ⟨h1.symm, ?_⟩
  obtain ⟨-, hs, hsW⟩ := vars_props hq hk
  obtain ⟨-, hs', hs'W⟩ := vars_props hq hk'
  rw [h1] at hs'W
  exact keyEqN_sound hroot hq ι r hH _ _ _ _ hs hs' hsW hs'W h2

include hroot hq in
/-- **A node with a known value takes it** in every unit where the query holds. -/
theorem makeCg_known (hH : Holds r (q.inst ι)) {k : V × SInterv V} (hk : k ∈ vars G U q)
    {c : ℕ} (h : cgKnown G U q k = some c) :
    eval r (instSub ι.val k.2) k.1 = ι.val k.1 c := by
  obtain ⟨-, hs, hsW⟩ := vars_props hq hk
  exact cstW_sound hq ι r hH (keyEqN_sound hroot hq ι r hH _) hs hsW (mem_cgKnown h)

include hroot hq in
/-- **INCONSISTENT means probability `0`.** -/
theorem prob_eq_zero_of_inconsistent [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    (h : makeCg G U q = none) (M : SCM G α) : prob M (q.inst ι) = 0 :=
  prob_zero_of_zeroQ hroot hq ι (makeCg_eq_none_iff.mp h) M

end Sound

end PearlDoCalculus.Ctf
