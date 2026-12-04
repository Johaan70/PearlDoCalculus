/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.Names
public import PearlDoCalculus.Ctf.Inconsistent

/-!
# The chain of a failed consistency test (phase 4, unit M8)

When the check of `Ctf/Check` fails (`zeroQ = false`, `def6 = false`), Definition 6 fails
for two variables `W_t` and `W'_{t'}` in one c-component (`bad_of_def6`): a common
observed parent has two different names (D1), or `W'` is a parent of `W` under a name
that is not the name of `W'_{t'}` (D2). This file builds from them a chain in the sense of
`Ctf/Inconsistent` (`exists_chain`):

* the elements are variables of the query, with the names of their parents (`sN`);
* consecutive elements share a latent parent: a shortest path from `W` to `W'` in the
  c-component (`reach_of_comp`, `exists_inj_path`), whose vertices are distinct; when
  `W = W'` (D1 only), the two variables of `W` are linked by `W`'s own randomness;
* the table of names `tab` answers, to the names of the parents of a variable, the name of
  the variable (`tab_eq`), and junk to names with junk (`tab_none`).

**Main results.** `PathN`, `exists_inj_path`, `LatAdj`, `reach_of_comp`, `sN`, `tab`,
`tab_eq`, `tab_none`, `bad_of_def6`, `exists_chain`.
-/

@[expose] public section

open PearlDoCalculus DAG

namespace PearlDoCalculus.Ctf

variable {V : Type} [DecidableEq V] [Fintype V]

/-! ## Shortest paths -/

section Paths

variable {R : V → V → Prop}

/-- A path of length `n` from `a` to `b` for the relation `R`. -/
def PathN (R : V → V → Prop) (n : ℕ) (a b : V) : Prop :=
  ∃ f : ℕ → V, f 0 = a ∧ f n = b ∧ ∀ i < n, R (f i) (f (i + 1))

omit [DecidableEq V] [Fintype V] in
theorem PathN.snoc {n : ℕ} {a b c : V} (h : PathN R n a b) (hbc : R b c) :
    PathN R (n + 1) a c := by
  obtain ⟨f, h0, hn, hs⟩ := h
  refine ⟨fun i => if i ≤ n then f i else c, by simp [h0], by simp, fun i hi => ?_⟩
  show R (if i ≤ n then f i else c) (if i + 1 ≤ n then f (i + 1) else c)
  by_cases hin : i < n
  · rw [if_pos hin.le, if_pos (Nat.succ_le_of_lt hin)]
    exact hs i hin
  · have hi' : i = n := by omega
    rw [if_pos (by omega), if_neg (by omega), hi', hn]
    exact hbc

omit [DecidableEq V] [Fintype V] in
/-- **A shortest path has distinct vertices.** -/
theorem exists_inj_path {a b : V} (h : ∃ n, PathN R n a b) :
    ∃ n, ∃ f : ℕ → V, f 0 = a ∧ f n = b ∧ (∀ i < n, R (f i) (f (i + 1))) ∧
      ∀ i ≤ n, ∀ j ≤ n, f i = f j → i = j := by
  classical
  have hspec := Nat.find_spec h
  have hmin : ∀ m < Nat.find h, ¬ PathN R m a b := fun m hm => Nat.find_min h hm
  generalize Nat.find h = n at hspec hmin
  obtain ⟨f, h0, hn, hs⟩ := hspec
  refine ⟨n, f, h0, hn, hs, ?_⟩
  have key : ∀ i j, i < j → j ≤ n → f i = f j → False := by
    intro i j hij hj he
    refine hmin (n - (j - i)) (by omega)
      ⟨fun k => if k ≤ i then f k else f (k + (j - i)), by simp [h0], ?_, fun k hk => ?_⟩
    · show (if n - (j - i) ≤ i then f (n - (j - i)) else f (n - (j - i) + (j - i))) = b
      split_ifs with h1
      · rw [show n - (j - i) = i by omega, he, show j = n by omega, hn]
      · rw [show n - (j - i) + (j - i) = n by omega, hn]
    · show R (if k ≤ i then f k else f (k + (j - i)))
        (if k + 1 ≤ i then f (k + 1) else f (k + 1 + (j - i)))
      by_cases hki : k < i
      · rw [if_pos hki.le, if_pos (show k + 1 ≤ i by omega)]
        exact hs k (by omega)
      · by_cases hk' : k = i
        · rw [if_pos (by omega), if_neg (by omega), hk', he,
            show i + 1 + (j - i) = j + 1 by omega]
          exact hs j (by omega)
        · rw [if_neg (by omega), if_neg (by omega), show k + 1 + (j - i) = k + (j - i) + 1 by omega]
          exact hs _ (by omega)
  intro i hi j hj he
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact (key i j h1 hj he).elim
  · exact h1
  · exact (key j i h1 hi he.symm).elim

end Paths

/-! ## Paths in a c-component -/

section Comp

variable {G : DAG V} {U : Finset V} {q : SQuery V}

variable (G U q) in
/-- Two vertices of variables share a latent parent. -/
def LatAdj (a b : V) : Prop :=
  a ∈ verts G U q ∧ b ∈ verts G U q ∧ ∃ u ∈ U, u ∈ G.parents a ∧ u ∈ G.parents b

/-- `ccIn G U T C` lies in every set that contains `C` and is closed under latent steps
inside `T`. -/
theorem ccIn_le {T C B : Finset V} (hC : C ⊆ B)
    (h : ∀ w ∈ T, ∀ b ∈ B, ((b ∈ U ∧ G.edge b w) ∨ (w ∈ U ∧ G.edge w b)) → w ∈ B) :
    IdAlgo.ccIn G U T C ⊆ B :=
  Finset.iterate_subset B (IdAlgo.ccStep G U T) (fun X hX w hw => by
    rcases Finset.mem_union.mp hw with h1 | h1
    · exact hX h1
    · obtain ⟨hwT, b, hb, hr⟩ := Finset.mem_filter.mp h1
      exact h w hwT b (hX hb) hr) C hC _

theorem path_verts {n : ℕ} {a b : V} (ha : a ∈ verts G U q) (h : PathN (LatAdj G U q) n a b) :
    b ∈ verts G U q := by
  obtain ⟨f, h0, hn, hs⟩ := h
  cases n with
  | zero => rw [← hn, h0]; exact ha
  | succ n => exact hn ▸ (hs n (Nat.lt_succ_self n)).2.1

/-- **The c-component of `W` is reachable from `W`** through vertices of variables that
share latent parents. -/
theorem reach_of_comp (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hq : q.Observed U) {W W' : V}
    (hW : W ∈ verts G U q) (h : W' ∈ comp G U q W) : ∃ n, PathN (LatAdj G U q) n W W' := by
  classical
  let B : Finset V := Finset.univ.filter fun v =>
    (v ∉ U → ∃ n, PathN (LatAdj G U q) n W v) ∧
    (v ∈ U → ∃ w, (∃ n, PathN (LatAdj G U q) n W w) ∧ G.edge v w)
  have hWU : W ∉ U := by
    obtain ⟨t, ht⟩ := mem_verts.mp hW
    exact (vars_props hq ht).1
  have hsub : IdAlgo.ccIn G U (verts G U q ∪ U) {W} ⊆ B := by
    refine ccIn_le (Finset.singleton_subset_iff.mpr ?_) ?_
    · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ => ⟨0, fun _ => W, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩,
        fun h => absurd h hWU⟩
    · intro w hw b hb hstep
      obtain ⟨hb1, hb2⟩ := (Finset.mem_filter.mp hb).2
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hstep with ⟨hbU, hbw⟩ | ⟨hwU, hwb⟩
      · have hwU : w ∉ U := fun hwU => hroot w hwU b hbw
        obtain ⟨w0, ⟨n, hp⟩, hbw0⟩ := hb2 hbU
        have hw0 : w0 ∈ verts G U q := path_verts hW hp
        have hwv : w ∈ verts G U q := (Finset.mem_union.mp hw).resolve_right hwU
        exact ⟨fun _ => ⟨n + 1, hp.snoc ⟨hw0, hwv, b, hbU, mem_parents.mpr hbw0,
          mem_parents.mpr hbw⟩⟩, fun h => absurd h hwU⟩
      · have hbU : b ∉ U := fun hbU => hroot b hbU w hwb
        exact ⟨fun h => absurd hwU h, fun _ => ⟨b, hb1 hbU, hwb⟩⟩
  have hW'U : W' ∉ U := (Finset.mem_filter.mp h).2
  exact (Finset.mem_filter.mp (hsub (Finset.mem_filter.mp h).1)).2.1 hW'U

end Comp

/-! ## The table of names -/

section Table

variable {G : DAG V} {U : Finset V} {q : SQuery V}

variable (G U q) in
/-- **The names of the observed parents of `W` under `t`** (`none` elsewhere). -/
noncomputable def sN (t : SInterv V) (W : V) : V → Option (Name G U q) :=
  fun P => if P ∈ G.parents W ∧ P ∉ U then slotName G U q t P else none

open Classical in
variable (G U q) in
/-- **The table of names**: to the names of the parents of a variable, the name of the
variable; junk otherwise. -/
noncomputable def tab (W : V) (τ : V → Option (Name G U q)) : Option (Name G U q) :=
  if h : ∃ t, (W, t) ∈ vars G U q ∧ sN G U q t W = τ then nameOf G U q W h.choose else none

theorem sN_apply {t : SInterv V} {W P : V} (hP : P ∈ G.parents W) (hPU : P ∉ U) :
    sN G U q t W P = slotName G U q t P := if_pos ⟨hP, hPU⟩

theorem sN_of_not {t : SInterv V} {W P : V} (h : ¬ (P ∈ G.parents W ∧ P ∉ U)) :
    sN G U q t W P = none := if_neg h

/-- **The table names a variable by its name.** -/
theorem tab_eq (hz : zeroQ G U q = false) {W : V} {t : SInterv V} (hk : (W, t) ∈ vars G U q) :
    tab G U q W (sN G U q t W) = nameOf G U q W t := by
  have hex : ∃ t', (W, t') ∈ vars G U q ∧ sN G U q t' W = sN G U q t W := ⟨t, hk, rfl⟩
  rw [tab, dif_pos hex]
  obtain ⟨hk', he⟩ := hex.choose_spec
  refine nameOf_eq_of_slots hz fun P hP hPU => ⟨?_, slotName_ne_none hk' hP hPU⟩
  have := congrFun he P
  rwa [sN_apply hP hPU, sN_apply hP hPU] at this

/-- **Junk in a parent gives junk.** -/
theorem tab_none {W P : V} {τ : V → Option (Name G U q)} (hP : P ∈ G.parents W) (hPU : P ∉ U)
    (hτ : τ P = none) : tab G U q W τ = none := by
  unfold tab
  split_ifs with h
  · obtain ⟨hk, he⟩ := h.choose_spec
    rw [← he, sN_apply hP hPU] at hτ
    exact absurd hτ (slotName_ne_none hk hP hPU)
  · rfl

end Table

/-! ## The chain -/

section Chain

variable {G : DAG V} {U : Finset V} {q : SQuery V}

/-- **A failed Definition 6**: two variables in one c-component, with a common observed
parent under two different names (D1), or the second a parent of the first under another
name than its own (D2). -/
theorem bad_of_def6 (hz : zeroQ G U q = false) (h : def6 G U q = false) :
    ∃ W t W' t', (W, t) ∈ vars G U q ∧ (W', t') ∈ vars G U q ∧ W' ∈ comp G U q W ∧
      ((∃ P ∈ G.parents W, P ∈ G.parents W' ∧ P ∉ U ∧
          slotName G U q t P ≠ slotName G U q t' P) ∨
        (W' ∈ G.parents W ∧ slotName G U q t W' ≠ nameOf G U q W' t')) := by
  have h' : ¬ ∀ k ∈ vars G U q, ∀ k' ∈ vars G U q, k'.1 ∈ comp G U q k.1 →
      (∀ P ∈ G.parents k.1, P ∈ G.parents k'.1 → P ∉ U →
        slotW G q (kTop G U q) P k.2 k'.2 = true) ∧
      (k'.1 ∈ G.parents k.1 → slotVarW G q (kTop G U q) k'.1 k.2 k'.2 = true) := by
    simpa [def6] using h
  by_contra hcon
  refine h' fun k hk k' hk' hc => ⟨fun P hP hP' hPU => ?_, fun hpar => ?_⟩
  · by_contra hs
    exact hcon ⟨k.1, k.2, k'.1, k'.2, hk, hk', hc, Or.inl ⟨P, hP, hP', hPU, fun he =>
      hs (slotW_of_slotName hz he (slotName_ne_none hk hP hPU))⟩⟩
  · by_contra hs
    exact hcon ⟨k.1, k.2, k'.1, k'.2, hk, hk', hc, Or.inr ⟨hpar, fun he =>
      hs (slotVarW_of_slotName hz he (nameOf_ne_none hk'))⟩⟩

/-- **The chain of a failed check**: its table is `tab`, and each element is a variable
with the names of its parents. -/
theorem exists_chain (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hq : q.Observed U)
    (hz : zeroQ G U q = false) (h6 : def6 G U q = false) :
    ∃ ch : Chain G U (Name G U q), ch.T = tab G U q ∧
      ∀ i ≤ ch.m, ∃ t, (ch.W i, t) ∈ vars G U q ∧ ch.τ i = sN G U q t (ch.W i) := by
  classical
  obtain ⟨W, t, W', t', hk, hk', hc, hbad⟩ := bad_of_def6 hz h6
  have hWv : W ∈ verts G U q := mem_verts.mpr ⟨t, hk⟩
  have hW'v : W' ∈ verts G U q := mem_verts.mpr ⟨t', hk'⟩
  by_cases hWW : W = W'
  · subst hWW
    obtain ⟨P, hP, -, hPU, hne⟩ : ∃ P ∈ G.parents W, P ∈ G.parents W ∧ P ∉ U ∧
        slotName G U q t P ≠ slotName G U q t' P := by
      rcases hbad with h | ⟨hpar, -⟩
      · exact h
      · exact absurd (G.rank_strict_mono _ _ (mem_parents.mp hpar)) (lt_irrefl _)
    have hne' : sN G U q t W ≠ sN G U q t' W := fun he => hne (by
      have := congrFun he P
      rwa [sN_apply hP hPU, sN_apply hP hPU] at this)
    refine ⟨{ m := 1, W := fun _ => W,
              τ := fun i => if i = 0 then sN G U q t W else sN G U q t' W,
              z := fun _ => W, T := tab G U q,
              W_obs := fun _ _ => (vars_props hq hk).1,
              z_src := fun _ _ => Or.inr ⟨rfl, rfl⟩,
              dist := fun i hi j hj _ hτ => ?_,
              ends := Or.inl ⟨P, hP, hP, hPU, ?_⟩ }, rfl, fun i hi => ?_⟩
    · by_contra hij
      apply hne'
      interval_cases i <;> interval_cases j <;> simp_all
    · show sN G U q t W P ≠ sN G U q t' W P
      rwa [sN_apply hP hPU, sN_apply hP hPU]
    · interval_cases i
      · exact ⟨t, hk, rfl⟩
      · exact ⟨t', hk', rfl⟩
  · obtain ⟨n, hpn⟩ := reach_of_comp hroot hq hWv hc
    obtain ⟨n, f, h0, hn, hs, hinj⟩ := exists_inj_path ⟨n, hpn⟩
    have hn0 : n ≠ 0 := fun h => hWW (by rw [← h0, ← hn, h])
    have hfv : ∀ i ≤ n, f i ∈ verts G U q := fun i hi => by
      rcases Nat.lt_or_eq_of_le hi with h | rfl
      · exact (hs i h).1
      · exact hn ▸ hW'v
    let tsel : ℕ → SInterv V := fun i =>
      if i = 0 then t else if i = n then t' else
        if h : ∃ s, (f i, s) ∈ vars G U q then h.choose else t
    have ht0 : tsel 0 = t := if_pos rfl
    have htn : tsel n = t' := by simp only [tsel, if_neg hn0, if_true]
    have htsel : ∀ i ≤ n, (f i, tsel i) ∈ vars G U q := by
      intro i hi
      by_cases hi0 : i = 0
      · rw [hi0, ht0, h0]; exact hk
      · by_cases hin : i = n
        · rw [hin, htn, hn]; exact hk'
        · have hex : ∃ s, (f i, s) ∈ vars G U q := mem_verts.mp (hfv i hi)
          simp only [tsel, if_neg hi0, if_neg hin, dif_pos hex]
          exact hex.choose_spec
    let zsel : ℕ → V := fun j =>
      if h : ∃ u ∈ U, u ∈ G.parents (f j) ∧ u ∈ G.parents (f (j + 1)) then h.choose else W
    have hW'U : W' ∉ U := (vars_props hq hk').1
    refine ⟨{ m := n, W := f, τ := fun i => sN G U q (tsel i) (f i), z := zsel,
              T := tab G U q,
              W_obs := fun i hi => (vars_props hq (htsel i hi)).1,
              z_src := fun j hj => Or.inl ?_,
              dist := fun i hi j hj hW _ => hinj i hi j hj hW,
              ends := ?_ }, rfl, fun i hi => ⟨tsel i, htsel i hi, rfl⟩⟩
    · have hex := (hs j hj).2.2
      simp only [zsel, dif_pos hex]
      exact hex.choose_spec
    · simp only [ht0, htn, h0, hn]
      rcases hbad with ⟨P, hP, hP', hPU, hne⟩ | ⟨hpar, hne⟩
      · refine Or.inl ⟨P, hP, hP', hPU, ?_⟩
        rwa [sN_apply hP hPU, sN_apply hP' hPU]
      · refine Or.inr ⟨hpar, ?_, ?_⟩
        · rw [sN_apply hpar hW'U]
          exact slotName_ne_none hk hpar hW'U
        · rw [sN_apply hpar hW'U, tab_eq hz hk']
          exact hne

end Chain

end PearlDoCalculus.Ctf
