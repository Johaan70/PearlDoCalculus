/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Nested.IdCheck
public import PearlDoCalculus.Nested.MarkovLat
public import PearlDoCalculus.ADMG.Represent

/-!
# The law statements for every latent DAG

Phase 3 proved its statements about the laws of latent DAGs for root latents: the observed
law is nested Markov (`nestedMarkov_lat`), the kernels of valid sequences are
interventional laws (`fixSeqK_eq_do`), and the ID check is the fixing check
(`idCheck_eq_idCheckF`). Here the hypothesis `hroot` is removed (`docs/design-phase3b.md`,
item 3).

**Relabelling.** A kernel whose values are relabelled coordinatewise, by equivalences
`e o : β o ≃ α o` (`relab`), has relabelled margins, fixings and kernels of valid
sequences (`sumOut_relab`, `margK_relab`, `fixK_relab`, `fixSeqK_relab`), and its
independences hold for the original kernel (`funOf_of_relab`, `kIndep_of_relab`,
`nestedMarkov_of_relab`).

**The transfer.** The representation `represent U M` of A8 (`ADMG/Represent`) lives on
`exo G U`, whose latents are roots, and has the same projection (`proj_exo`). Its observed
kernel is that of `M`, relabelled by reading each constant response function
(`respObsEquiv`, `obsK_represent`), and it is positive when `M` is
(`marginal_represent_pos`). So the phase-3 results for the representation give them for
`M` (`nestedMarkov_general`, `fixSeqK_eq_do_general`). The ID check needs no model: A5
(`idCheck_exo`) moves it to `exo G U` (`idCheck_eq_idCheckF_general`).

The value types are in `Type`, as in A4 and A8. Every value type of a model is nonempty
(`nonempty_of_model`), so the hypothesis `[∀ v, Nonempty (α v)]` of phase 3 is not
needed.

**Main results.** `relab`, `fixSeqK_relab`, `nestedMarkov_of_relab`, `respObsEquiv`,
`obsK_represent`, `nestedMarkov_general`, `fixSeqK_eq_do_general`,
`idCheck_eq_idCheckF_general`.
-/

@[expose] public section

open PearlDoCalculus PearlDoCalculus.DAG PearlDoCalculus.DAG.CausalModel DoCalculus
open scoped ENNReal

namespace PearlDoCalculus.ADMG

/-! ## Relabelling the values of a kernel -/

section relabel

variable {O : Type*} [DecidableEq O] [Fintype O] {α β : O → Type*} (e : ∀ o, β o ≃ α o)

/-- **Relabel the values of an assignment coordinatewise.** -/
def relab {S : Finset O} : Assignment (α := β) S ≃ Assignment (α := α) S :=
  Equiv.piCongrRight fun v => e v.1

theorem relab_setOn {T : Finset O} (x : Assignment (α := β) (Finset.univ : Finset O))
    (y : Assignment (α := β) T) : relab e (setOn x y) = setOn (relab e x) (relab e y) := by
  funext v
  show e v.1 (setOn x y v) = setOn (relab e x) (relab e y) v
  unfold setOn
  split_ifs <;> rfl

theorem sumOut_relab (T : Finset O) (p : Kern α) :
    sumOut T (fun y => p (relab e y)) = fun y => sumOut T p (relab e y) := by
  funext x
  unfold sumOut
  simp only [relab_setOn]
  exact Equiv.tsum_eq (relab e) (fun z => p (setOn (relab e x) z))

theorem margK_relab (W S : Finset O) (p : Kern α) :
    margK W S (fun y => p (relab e y)) = fun y => margK W S p (relab e y) :=
  sumOut_relab e _ p

theorem fixK_relab (A : ADMG O) (W : Finset O) (r : O) (p : Kern α) :
    A.fixK W r (fun y => p (relab e y)) = fun y => A.fixK W r p (relab e y) := by
  funext x
  unfold fixK
  rw [margK_relab, margK_relab]

/-- **The kernels of a valid sequence are relabelled with the kernel.** -/
theorem fixSeqK_relab (A : ADMG O) : ∀ (l : List O) (W : Finset O) (p : Kern α),
    A.fixSeqK W l (fun y => p (relab e y)) = fun y => A.fixSeqK W l p (relab e y)
  | [], _, _ => rfl
  | r :: l, W, p => by
    rw [fixSeqK_cons, fixSeqK_cons, fixK_relab, fixSeqK_relab A l]

theorem funOf_of_relab {W X Y Z : Finset O} {p : Kern α}
    (h : FunOf W (fun y => p (relab e y)) X Y Z) : FunOf W p X Y Z := by
  intro x x' hxx'
  have h' := h ((relab e).symm x) ((relab e).symm x') fun v hv => by
    show (e v).symm (x ⟨v, Finset.mem_univ v⟩) = (e v).symm (x' ⟨v, Finset.mem_univ v⟩)
    rw [hxx' v hv]
  simp only [margK_relab, Equiv.apply_symm_apply] at h'
  exact h'

theorem kIndep_of_relab {W X Y Z : Finset O} {p : Kern α}
    (h : KIndep W (fun y => p (relab e y)) X Y Z) : KIndep W p X Y Z :=
  h.imp (And.imp_right (funOf_of_relab e)) (And.imp_right (funOf_of_relab e))

/-- **A relabelled nested Markov kernel is nested Markov.** -/
theorem nestedMarkov_of_relab {A : ADMG O} {p : Kern α}
    (h : A.NestedMarkov (fun y => p (relab e y))) : A.NestedMarkov p := by
  intro l hl X Y Z hXY hXZ hYZ hsep
  have := h l hl X Y Z hXY hXZ hYZ hsep
  rw [fixSeqK_relab] at this
  exact kIndep_of_relab e this

end relabel

end PearlDoCalculus.ADMG

namespace PearlDoCalculus.Nested

open ADMG

section general

variable {V : Type} [DecidableEq V] [Fintype V] {α : V → Type} {G : DAG V} {U : Finset V}

/-- **Every value type of a model is nonempty**: the joint law has a point. -/
theorem nonempty_of_model (M : G.CausalModel α) (v : V) : Nonempty (α v) :=
  let ⟨t, _⟩ := M.fullJoint.support_nonempty
  ⟨t ⟨v, Finset.mem_univ v⟩⟩

variable (G U α) in
/-- At an observed vertex, a constant response function is its value. -/
def respObsEquiv (o : {v // v ∉ U}) : obsα (respTypes G U α) U o ≃ obsα α U o where
  toFun r := r (emptyArg o.2)
  invFun := wrapV G U
  left_inv r := ((eq_wrapV_iff o.2 r _).mpr rfl).symm
  right_inv _ := rfl

/-- The pushforward by `wrapR`, at a wrapped assignment of an observed set. -/
theorem map_wrapR_apply {S : Finset V} (hS : S ⊆ Uᶜ) (P : PMF (Assignment (α := α) S))
    (a : Assignment (α := α) S) : (P.map (wrapR G U)) (wrapR G U a) = P a := by
  rw [PMF.map_apply, tsum_eq_single a]
  · rw [if_pos rfl]
  · intro b hb
    rw [if_neg]
    intro h
    apply hb
    funext v
    exact (congrFun (congrFun h v) (emptyArg (Finset.mem_compl.mp (hS v.2)))).symm

variable [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]

/-- **The observed kernel of the representation** is that of `M`, relabelled. -/
theorem obsK_represent (M : G.CausalModel α) :
    obsK U (represent U M) = fun y => obsK U M (relab (respObsEquiv α G U) y) := by
  funext y
  unfold obsK
  have e : toObs U y = wrapR G U (toObs U (relab (respObsEquiv α G U) y)) :=
    funext fun v => (eq_wrapV_iff (Finset.mem_compl.mp v.2) _ _).mpr rfl
  rw [marginal_represent M (Finset.Subset.refl _), e, map_wrapR_apply (Finset.Subset.refl _)]

/-- The representation of a positive model is positive. -/
theorem marginal_represent_pos (M : G.CausalModel α) (hpos : ∀ b, M.marginal Uᶜ b ≠ 0) :
    ∀ b, (represent U M).marginal Uᶜ b ≠ 0 := by
  intro b
  rw [← wrapR_unwrapR (Finset.Subset.refl _) b, marginal_represent M (Finset.Subset.refl _),
    map_wrapR_apply (Finset.Subset.refl _)]
  exact hpos _

end general

variable {V : Type} [DecidableEq V] [Fintype V] {α : V → Type} {G : DAG V} {U : Finset V}

/-- **The observed law of every latent DAG is nested Markov** for the latent projection:
`nestedMarkov_lat` without the hypothesis that the latents are roots. -/
theorem nestedMarkov_general (M : G.CausalModel α) (hpos : ∀ b, M.marginal Uᶜ b ≠ 0) :
    (ADMG.proj G U).NestedMarkov (obsK U M) := by
  let _ := M.fin
  let _ := M.deq
  have _ : ∀ v, Nonempty (respTypes G U α v) := fun v =>
    ⟨fun _ => Classical.choice (nonempty_of_model M v)⟩
  have h := nestedMarkov_lat (exo_root G U) (represent U M) (marginal_represent_pos M hpos)
  rw [proj_exo, obsK_represent] at h
  exact nestedMarkov_of_relab _ h

open Classical in
/-- **The kernel of a valid sequence is an interventional law** in every latent DAG:
`fixSeqK_eq_do` without the hypothesis that the latents are roots. -/
theorem fixSeqK_eq_do_general (M : G.CausalModel α) (hpos : ∀ b, M.marginal Uᶜ b ≠ 0)
    (l : List {v // v ∉ U}) (hl : (ADMG.proj G U).ValidSeq ∅ l)
    (xv : Assignment (α := α) (l.toFinset.map (Function.Embedding.subtype _)))
    (a : Assignment (α := α) Uᶜ) :
    (doModel M (l.toFinset.map (Function.Embedding.subtype _)) xv).marginal Uᶜ a =
      if (∀ v : {v // v ∈ l.toFinset.map (Function.Embedding.subtype _)},
          a ⟨v.1, map_subtype_subset l.toFinset v.2⟩ = xv v)
        then (ADMG.proj G U).fixSeqK ∅ l (obsK U M) ((toObs U).symm a) else 0 := by
  let _ := M.fin
  let _ := M.deq
  have _ : ∀ v, Nonempty (respTypes G U α v) := fun v =>
    ⟨fun _ => Classical.choice (nonempty_of_model M v)⟩
  have hX := map_subtype_subset (U := U) l.toFinset
  have h := fixSeqK_eq_do (exo_root G U) (represent U M) (marginal_represent_pos M hpos) l
    (by rw [proj_exo]; exact hl) (wrapR G U xv) (wrapR G U a)
  rw [marginal_do_represent M hX (Finset.Subset.refl _), map_wrapR_apply (Finset.Subset.refl _),
    proj_exo, obsK_represent, fixSeqK_relab] at h
  rw [h]
  by_cases hc : ∀ v : {v // v ∈ l.toFinset.map (Function.Embedding.subtype _)},
      a ⟨v.1, map_subtype_subset l.toFinset v.2⟩ = xv v
  · rw [if_pos hc]
    exact if_pos fun v => congrArg (wrapV G U) (hc v)
  · rw [if_neg hc]
    exact if_neg fun h' => hc fun v =>
      congrFun (h' v) (emptyArg (Finset.mem_compl.mp (hX v.2)))

end PearlDoCalculus.Nested

namespace PearlDoCalculus.Nested

variable {V : Type*} [DecidableEq V] [Fintype V] {G : DAG V} {U : Finset V}

/-- **The ID check is the fixing check** for every latent DAG: `idCheck_eq_idCheckF`
without the hypothesis that the latents are roots, by A5. -/
theorem idCheck_eq_idCheckF_general {X Y : Finset {v // v ∉ U}} (hXY : Disjoint X Y) :
    IdAlgo.idCheck G U (X.map (Function.Embedding.subtype _))
        (Y.map (Function.Embedding.subtype _)) = (ADMG.proj G U).idCheckF X Y := by
  rw [← ADMG.idCheck_exo G U _ _ (map_subtype_subset X) (map_subtype_subset Y),
    idCheck_eq_idCheckF (ADMG.exo_root G U) hXY, ADMG.proj_exo]

end PearlDoCalculus.Nested
