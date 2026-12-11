/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.IdcAmended

/-!
# A suspected counterexample to conjecture R

`docs/design-phase4b.md`, unit B11. The query

`P(V3_{v1=0} = 1 | V1_{v0=0} = 0, V2_{v0=0} = 0, V2_{v0=1} = 1)`

on the chain `V0 → V1 → V2 → V3` (`chain`), and on the chain with a latent common cause
of `V0` and `V3` (`chain03`, the graph the search found it on). This file proves, for both
graphs:

* **the amended IDC\* says NO** (`idcStarA_chain`, `idcStarA_chain03`), and so does the
  frozen `idcStar`; the query is residual (`residual_chain`, `residual_chain03`);
* **the query is identifiable**, for every set of values (`identifiable_chain`,
  `identifiable_chain03`).

Conjecture R says that every residual query is not identifiable for some sets of values.

**Identifiability.** δ gives `V1_{v0=0} = 0` and `V2_{v0=0} = 0`. The only parent of `V2` is
`V1`, so in every unit of δ `V2` answers `0` to `V1 = 0`: `V2_{v1=0} = 0`. By composition
`V3_{v1=0} = V3_{v2=0}` there (`holds_joint_iff`). The event `V3_{v2=0} = 1` reads the
response function of `V3` and the latent; δ reads those of `V1` and `V2`. They are
independent (`prob_joint`), so `P(γ | δ) = P(V3_{v2=0} = 1)` (`cond_eq`), which the check
identifies (`ctfCheck_sound`).

**The NO.** Line 4's test is d-separation in the twin graph of the copies, where
`V2_{v1=0}`, `V2_{v0=0}` and `V2_{v0=1}` are three nodes with a common response node
`R2`. The path `V3_{v1=0} ← V2_{v1=0} ← R2` leads to both copies of `V2` in δ, and, through
the collider `V2_{v0=1}`, which δ observes, to `V1_{v0=0}` (`test4_V1`, `test4_V2`). So no
event of δ moves, and line 5's check fails on δ. `decide` does not evaluate `dsepSetB` on
the twin graph: it has to compare subscripts that are equal as functions but not by
definition, and the comparison is stuck at a cast along `funext`. The open paths are
therefore given by hand (`dsepSetB_false`), and `decide +kernel` checks the facts about
copies and the checks of line 5 (`Facts`).

**Main results.** `chain`, `chain03`, `setAt`, `gamma`, `delta`, `Shape`, `Facts`,
`holds_joint_iff`, `prob_joint`, `cond_eq`, `identifiable`, `idcStarA_no`, `idcStar_no`,
`residual`, `possible`, and the statements for the two graphs.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus PearlDoCalculus.Ctf
open scoped ENNReal

namespace Examples.RCounter

/-! ## The query -/

section General

variable {V : Type} [DecidableEq V]

/-- The subscript that sets `v` to the label `n`. -/
def setAt (v : V) (n : ℕ) : SInterv V := fun u => if u = v then some n else none

/-- δ: `b_{a=0} = 0, c_{a=0} = 0, c_{a=1} = 1`. -/
def delta (a b c : V) : SQuery V := [⟨b, setAt a 0, 0⟩, ⟨c, setAt a 0, 0⟩, ⟨c, setAt a 1, 1⟩]

/-- γ: `d_{b=0} = 1`. -/
def gamma (b d : V) : SQuery V := [⟨d, setAt b 0, 1⟩]

variable {α : V → Type}

theorem inst_setAt_self (f : ∀ v, ℕ → α v) (v : V) (n : ℕ) :
    instSub f (setAt v n) v = some (f v n) := by simp [instSub, setAt]

theorem inst_setAt_ne (f : ∀ v, ℕ → α v) {u v : V} (h : u ≠ v) (n : ℕ) :
    instSub f (setAt v n) u = none := by simp [instSub, setAt, h]

variable [Fintype V]

/-- **The shape of the graph**: `b`'s only parent is `a`, `c`'s is `b`, and `d`'s parents
are among `c` and the latents, which are roots. -/
structure Shape (G : DAG V) (U : Finset V) (a b c d : V) : Prop where
  root : ∀ u ∈ U, ∀ w, ¬ G.edge w u
  pb : ∀ w, G.edge w b → w = a
  pc : ∀ w, G.edge w c → w = b
  pd : ∀ w, G.edge w d → w = c ∨ w ∈ U
  aU : a ∉ U
  bU : b ∉ U
  cU : c ∉ U
  dU : d ∉ U
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d

variable {G : DAG V} {U : Finset V} {a b c d : V}

/-! ## The query is identifiable -/

/-- **Composition**: on the units of δ, `d_{b=0} = 1` exactly when `d_{c=0} = 1`. -/
theorem holds_joint_iff (S : Shape G U a b c d) (f : ∀ v, ℕ → α v) (r : Profile G α) :
    Holds r ((gamma b d ++ delta a b c).instF f) ↔
      Holds r ((gamma c d).instF f) ∧ Holds r ((delta a b c).instF f) := by
  have key : Holds r ((delta a b c).instF f) →
      eval r (instSub f (setAt b 0)) d = eval r (instSub f (setAt c 0)) d := by
    intro h
    rw [holds_instF_iff] at h
    have hb : eval r (instSub f (setAt a 0)) b = f b 0 := h ⟨b, setAt a 0, 0⟩ (by simp [delta])
    have hc : eval r (instSub f (setAt a 0)) c = f c 0 := h ⟨c, setAt a 0, 0⟩ (by simp [delta])
    have hc' : eval r (instSub f (setAt b 0)) c = f c 0 := by
      rw [← hc, eval_of_none _ (inst_setAt_ne f S.bc.symm 0),
        eval_of_none _ (inst_setAt_ne f S.ac.symm 0)]
      congr 1
      funext p
      obtain ⟨p, hp⟩ := p
      obtain rfl := S.pc p (mem_parents.mp hp)
      rw [hb, eval_of_some _ (inst_setAt_self f p 0)]
    rw [eval_of_none _ (inst_setAt_ne f S.bd.symm 0), eval_of_none _ (inst_setAt_ne f S.cd.symm 0)]
    congr 1
    funext p
    obtain ⟨p, hp⟩ := p
    rcases S.pd p (mem_parents.mp hp) with rfl | hU
    · rw [hc', eval_of_some _ (inst_setAt_self f p 0)]
    · exact eval_root r (S.root p hU) (inst_setAt_ne f (fun h : p = b => S.bU (h ▸ hU)) 0)
        (inst_setAt_ne f (fun h : p = c => S.cU (h ▸ hU)) 0)
  have happ : ∀ l l' : List (Atom α), Holds r (l ++ l') ↔ Holds r l ∧ Holds r l' :=
    fun l l' => List.forall_mem_append
  rw [instF_append, happ]
  refine and_congr_left fun h => ?_
  simp only [holds_instF_iff, gamma, List.mem_singleton, forall_eq, key h]

/-- The rewritten γ reads the response functions of `d` and the latents. -/
theorem dependsOn_gamma (S : Shape G U a b c d) (f : ∀ v, ℕ → α v) :
    Ctf.DependsOn (fun r : Profile G α => Holds r ((gamma c d).instF f)) (insert d U) := by
  intro r s hrs
  have : eval r (instSub f (setAt c 0)) d = eval s (instSub f (setAt c 0)) d := by
    rw [eval_of_none _ (inst_setAt_ne f S.cd.symm 0), eval_of_none _ (inst_setAt_ne f S.cd.symm 0),
      hrs d (Finset.mem_insert_self _ _)]
    congr 1
    funext p
    obtain ⟨p, hp⟩ := p
    rcases S.pd p (mem_parents.mp hp) with rfl | hU
    · rw [eval_of_some _ (inst_setAt_self f p 0), eval_of_some _ (inst_setAt_self f p 0)]
    · have hn := inst_setAt_ne f (fun h : p = c => S.cU (h ▸ hU)) 0
      rw [eval_of_none _ hn, eval_of_none _ hn, hrs p (Finset.mem_insert_of_mem hU)]
      congr 1
      funext w
      exact (S.root p hU _ (mem_parents.mp w.2)).elim
  simp only [holds_instF_iff, gamma, List.mem_singleton, forall_eq, this]

/-- δ reads the response functions of `b` and `c`. -/
theorem dependsOn_delta (S : Shape G U a b c d) (f : ∀ v, ℕ → α v) :
    Ctf.DependsOn (fun r : Profile G α => Holds r ((delta a b c).instF f)) {b, c} := by
  intro r s hrs
  have hb : ∀ n, eval r (instSub f (setAt a n)) b = eval s (instSub f (setAt a n)) b := by
    intro n
    rw [eval_of_none _ (inst_setAt_ne f S.ab.symm n), eval_of_none _ (inst_setAt_ne f S.ab.symm n),
      hrs b (by simp)]
    congr 1
    funext p
    obtain ⟨p, hp⟩ := p
    obtain rfl := S.pb p (mem_parents.mp hp)
    rw [eval_of_some _ (inst_setAt_self f p n), eval_of_some _ (inst_setAt_self f p n)]
  have hc : ∀ n, eval r (instSub f (setAt a n)) c = eval s (instSub f (setAt a n)) c := by
    intro n
    rw [eval_of_none _ (inst_setAt_ne f S.ac.symm n), eval_of_none _ (inst_setAt_ne f S.ac.symm n),
      hrs c (by simp)]
    congr 1
    funext p
    obtain ⟨p, hp⟩ := p
    obtain rfl := S.pc p (mem_parents.mp hp)
    exact hb n
  simp only [holds_instF_iff, delta, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, hb, hc]

omit [Fintype V] in
/-- The rewritten γ uses labels of the query only. -/
theorem labels_gamma (a b c d v : V) :
    (gamma c d).labelsAt v ⊆ (gamma b d ++ delta a b c).labelsAt v := by
  rintro n ⟨e, he, h⟩
  simp only [gamma, List.mem_singleton] at he
  subst he
  rcases h with ⟨h1, h2⟩ | h
  · exact ⟨⟨d, setAt b 0, 1⟩, by simp [gamma], Or.inl ⟨h1, h2⟩⟩
  · simp only [setAt] at h
    split_ifs at h with hv
    exact ⟨⟨c, setAt a 0, 0⟩, by simp [delta], Or.inl ⟨hv.symm, by simpa using h⟩⟩

theorem observed_gamma (S : Shape G U a b c d) : (gamma c d).Observed U := by
  intro e he
  simp only [gamma, List.mem_singleton] at he
  subst he
  exact ⟨S.dU, fun u hu => if_neg fun h : u = c => S.cU (h ▸ hu)⟩

variable [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]

/-- **Independence**: `P(γ, δ) = P(d_{c=0} = 1) P(δ)` in every model. -/
theorem prob_joint (S : Shape G U a b c d) (f : ∀ v, ℕ → α v) (M : SCM G α) :
    prob M ((gamma b d ++ delta a b c).instF f) =
      prob M ((gamma c d).instF f) * prob M ((delta a b c).instF f) := by
  rw [prob_eq_pr, prob_eq_pr, prob_eq_pr, pr_congr M (holds_joint_iff S f)]
  refine pr_and_of_disjoint M (dependsOn_gamma S f) (dependsOn_delta S f) ?_
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
  rcases hx with rfl | hx <;> rcases hx' with rfl | rfl
  · exact S.bd rfl
  · exact S.cd rfl
  · exact S.bU hx
  · exact S.cU hx

/-- **`P(d_{b=0} = 1 | δ) = P(d_{c=0} = 1)`** in every model where δ is possible. -/
theorem cond_eq (S : Shape G U a b c d) (f : ∀ v, ℕ → α v) (M : SCM G α)
    (h : prob M ((delta a b c).instF f) ≠ 0) :
    prob M ((gamma b d ++ delta a b c).instF f) / prob M ((delta a b c).instF f) =
      prob M ((gamma c d).instF f) := by
  rw [prob_joint S, ENNReal.mul_div_cancel_right h (prob_ne_top _ _)]

/-- **The query is identifiable**, for every set of values, when the check passes on the
rewritten γ. -/
theorem identifiable (S : Shape G U a b c d) (h : ctfCheck G U (gamma c d) = true) :
    IdcAll G U (gamma b d) (delta a b c) := by
  intro β _ _ ι M₁ M₂ hA hpos h1 h2
  rw [cond_eq S _ _ h1, cond_eq S _ _ h2]
  exact ctfCheck_sound S.root (observed_gamma S) h β (ι.restrict (labels_gamma a b c d))
    M₁ M₂ hA hpos

end General

/-! ## The amended IDC\* says NO -/

/-- **An open walk refutes the computed d-separation of sets.** -/
theorem dsepSetB_false {W : Type} [DecidableEq W] [Fintype W] {H : DAG W} {Z X Y : Finset W}
    {x y : W} (hx : x ∈ X) (hy : y ∈ Y) (p : Walk H x y) (hp : ¬ Walk.Blocked Z p) :
    Computable.dsepSetB H Z X Y = false := by
  rw [Bool.eq_false_iff]
  intro h
  rw [Computable.dsepSetB_iff] at h
  exact hp (DAG.dsepPath_iff_dsep.mp (h x hx y hy) p)

section No

variable {V : Type} [DecidableEq V] [Fintype V] {G : DAG V} {U : Finset V} {a b c d : V}

/-- The copies of the twin graph of `γ ∧ δ`. -/
abbrev Cop (G : DAG V) (U : Finset V) (a b c d : V) : Finset (V × SInterv V) :=
  vars G U (gamma b d ++ delta a b c)

/-- **The facts that the NO uses**, each one computed: the copies, their minimized
subscripts, and the checks of lines 1 to 3 and 5. -/
structure Facts (G : DAG V) (U : Finset V) (a b c d : V) : Prop where
  kd : (d, setAt b 0) ∈ Cop G U a b c d
  kc : (c, setAt b 0) ∈ Cop G U a b c d
  kb0 : (b, setAt a 0) ∈ Cop G U a b c d
  kb1 : (b, setAt a 1) ∈ Cop G U a b c d
  kc0 : (c, setAt a 0) ∈ Cop G U a b c d
  kc1 : (c, setAt a 1) ∈ Cop G U a b c d
  eb : copyOf G ⟨b, setAt a 0, 0⟩ = (b, setAt a 0)
  ec0 : copyOf G ⟨c, setAt a 0, 0⟩ = (c, setAt a 0)
  ec1 : copyOf G ⟨c, setAt a 1, 1⟩ = (c, setAt a 1)
  ed : copyOf G ⟨d, setAt b 0, 1⟩ = (d, setAt b 0)
  m1 : minimize G (setAt b 0) c = setAt b 0
  m2 : minimize G (setAt a 1) b = setAt a 1
  bc : b ∈ G.parents c
  cd : c ∈ G.parents d
  imp : impliedB G U ([] ++ [] ++ delta a b c) ⟨d, setAt b 0, 1⟩ = false
  z1 : zeroQ G U (delta a b c) = false
  z2 : zeroQ G U (gamma b d ++ delta a b c) = false
  ck1 : ctfCheck G U (delta a b c) = false
  ck2 : ctfCheck G U (gamma b d ++ delta a b c) = false

theorem mem_tSet_subSet {K S : Finset (V × SInterv V)} {k : V × SInterv V}
    {hk : k ∈ K} : (Sum.inl ⟨k, hk⟩ : TNode K) ∈ tSet (subSet K S) ↔ k ∈ S := by
  simp [mem_tSet, subSet]

omit [DecidableEq V] [Fintype V] in
theorem inr_notMem_tSet {K : Finset (V × SInterv V)} {A : Finset {k // k ∈ K}} {v : V} :
    (Sum.inr v : TNode K) ∉ tSet A := by
  simp [mem_tSet]

/-- The edge from a response node to a copy. -/
theorem edge_resp {K : Finset (V × SInterv V)} {v : V} {t : SInterv V} (h : (v, t) ∈ K) :
    (twinG G U K).edge (.inr v) (.inl ⟨(v, t), h⟩) := Or.inl rfl

/-- The edge from a copy to a copy of a child. -/
theorem edge_copy {K : Finset (V × SInterv V)} {v w : V} {s t : SInterv V} (hv : (v, s) ∈ K)
    (hw : (w, t) ∈ K) (hp : v ∈ G.parents w) (hU : v ∉ U) (ht : t v = none)
    (hm : minimize G t v = s) :
    (twinG G U K).edge (.inl ⟨(v, s), hv⟩) (.inl ⟨(w, t), hw⟩) := ⟨hp, hU, ht, hm.symm⟩

/-- **Line 4's test fails** on an event whose copy has an open walk to a copy of γ. -/
theorem test4_false {γ δ : SQuery V} {e : SAtom V} {k x : V × SInterv V}
    (he : copyOf G e = k) (hk : k ∈ vars G U (γ ++ δ)) (hx : x ∈ vars G U (γ ++ δ))
    (hxγ : x ∈ γ.copies G) (hxδ : x ∉ δ.copies G)
    (p : Walk (cutOut (twinG G U (vars G U (γ ++ δ))) {.inl ⟨k, hk⟩}) (.inl ⟨x, hx⟩) (.inl ⟨k, hk⟩))
    (hp : ¬ Walk.Blocked (tSet (subSet (vars G U (γ ++ δ)) ((δ.copies G).erase k))) p) :
    test4 G U γ δ e = false := by
  subst he
  unfold test4
  rw [dif_pos hk, dsepSetB_false (mem_tSet_subSet.mpr (Finset.mem_sdiff.mpr
    ⟨hxγ, fun h => hxδ (Finset.mem_of_mem_erase h)⟩)) (Finset.mem_singleton_self _) p hp,
    Bool.and_false]

omit [Fintype V] in
theorem setAt_ne {u v : V} {m n : ℕ} (h : u ≠ v ∨ m ≠ n) : setAt u m ≠ setAt v n := by
  intro e
  have h1 := congrFun e u
  simp only [setAt, if_true] at h1
  split_ifs at h1 with huv
  · rcases h with h | h
    · exact h huv
    · exact h (Option.some.inj h1)

theorem copies_delta (S : Shape G U a b c d) (F : Facts G U a b c d) :
    (delta a b c).copies G = {(b, setAt a 0), (c, setAt a 0), (c, setAt a 1)} := by
  have hb : ∀ n, setAt a n b = none := fun n => if_neg S.ab.symm
  have hc : ∀ n, setAt a n c = none := fun n => if_neg S.ac.symm
  simp [SQuery.copies, delta, hb, hc, F.eb, F.ec0, F.ec1]

theorem copies_gamma (S : Shape G U a b c d) (F : Facts G U a b c d) :
    (gamma b d).copies G = {(d, setAt b 0)} := by
  have hd : setAt b 0 d = none := if_neg S.bd.symm
  simp [SQuery.copies, gamma, hd, F.ed]

/-- **The copies of `V2` in δ stay**: `V3_{v1=0} ← V2_{v1=0} ← R2 → V2_{v0=n}` is open. -/
theorem test4_V2 (S : Shape G U a b c d) (F : Facts G U a b c d) {n m : ℕ}
    (he : copyOf G ⟨c, setAt a n, m⟩ = (c, setAt a n)) (hk : (c, setAt a n) ∈ Cop G U a b c d) :
    test4 G U (gamma b d) (delta a b c) ⟨c, setAt a n, m⟩ = false := by
  have hx : (d, setAt b 0) ∉ (delta a b c).copies G := by
    simp [copies_delta S F, S.bd.symm, S.cd.symm]
  have n1 : setAt b 0 ≠ setAt a n := setAt_ne (Or.inl S.ab.symm)
  have n2 : ∀ k, setAt b 0 ≠ setAt a k := fun k => setAt_ne (Or.inl S.ab.symm)
  refine test4_false he hk F.kd (by simp [copies_gamma S F]) hx
    (.bwd (b := .inl ⟨_, F.kc⟩) ⟨edge_copy F.kc F.kd F.cd S.cU (if_neg S.bc.symm) F.m1, ?_⟩
      (.bwd (b := .inr c) ⟨edge_resp F.kc, by simp⟩ (.fwd ⟨edge_resp hk, by simp⟩ (.nil _)))) ?_
  · simp [n1]
  · simp only [Walk.Blocked, Walk.blockedAux, not_or]
    refine ⟨?_, inr_notMem_tSet, not_false⟩
    rw [mem_tSet_subSet, copies_delta S F]
    simp [n2, S.bc.symm]

/-- **The copy of `V1` in δ stays**: the walk goes on through the collider `V2_{v0=1}`,
which δ observes: `… R2 → V2_{v0=1} ← V1_{v0=1} ← R1 → V1_{v0=0}`. -/
theorem test4_V1 (S : Shape G U a b c d) (F : Facts G U a b c d) :
    test4 G U (gamma b d) (delta a b c) ⟨b, setAt a 0, 0⟩ = false := by
  have hx : (d, setAt b 0) ∉ (delta a b c).copies G := by
    simp [copies_delta S F, S.bd.symm, S.cd.symm]
  have n2 : ∀ k, setAt b 0 ≠ setAt a k := fun k => setAt_ne (Or.inl S.ab.symm)
  have n3 : setAt a 1 ≠ setAt a 0 := setAt_ne (Or.inr one_ne_zero)
  have hZ : (.inl ⟨_, F.kc1⟩ : TNode (Cop G U a b c d)) ∈
      tSet (subSet (Cop G U a b c d) (((delta a b c).copies G).erase (b, setAt a 0))) := by
    rw [mem_tSet_subSet, copies_delta S F]
    simp [S.bc.symm]
  refine test4_false F.eb F.kb0 F.kd (by simp [copies_gamma S F]) hx
    (.bwd (b := .inl ⟨_, F.kc⟩) ⟨edge_copy F.kc F.kd F.cd S.cU (if_neg S.bc.symm) F.m1, ?_⟩
      (.bwd (b := .inr c) ⟨edge_resp F.kc, by simp⟩
        (.fwd (b := .inl ⟨_, F.kc1⟩) ⟨edge_resp F.kc1, by simp⟩
          (.bwd (b := .inl ⟨_, F.kb1⟩) ⟨edge_copy F.kb1 F.kc1 F.bc S.bU (if_neg S.ab.symm) F.m2, ?_⟩
            (.bwd (b := .inr b) ⟨edge_resp F.kb1, by simp⟩
              (.fwd ⟨edge_resp F.kb0, by simp⟩ (.nil _))))))) ?_
  · simp [S.bc.symm]
  · simp [n3]
  · simp only [Walk.Blocked, Walk.blockedAux, not_or, not_forall, not_not]
    refine ⟨?_, inr_notMem_tSet, ⟨_, hZ, Relation.ReflTransGen.refl⟩, ?_, inr_notMem_tSet, not_false⟩
    · rw [mem_tSet_subSet, copies_delta S F]
      simp [n2, S.bc.symm]
    · rw [mem_tSet_subSet, copies_delta S F]
      simp [n3, S.bc]

/-- No event of δ moves. -/
theorem find_none (S : Shape G U a b c d) (F : Facts G U a b c d) :
    (delta a b c).find? (test4 G U (gamma b d) (delta a b c)) = none := by
  have h1 := test4_V1 S F
  have h2 := test4_V2 S F F.ec0 F.kc0
  have h3 := test4_V2 S F F.ec1 F.kc1
  rw [List.find?_eq_none]
  intro e he
  simp only [delta, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · rw [h1]; exact Bool.false_ne_true
  · rw [h2]; exact Bool.false_ne_true
  · rw [h3]; exact Bool.false_ne_true

/-- S2 drops nothing. -/
theorem dropImplied_gamma (F : Facts G U a b c d) :
    dropImplied G U (gamma b d) (delta a b c) = gamma b d := by
  simp only [dropImplied, gamma, dropImpliedAux]
  rw [if_neg (by rw [F.imp]; exact Bool.false_ne_true)]
  rfl

/-- **The amended IDC\* says NO.** -/
theorem idcStarA_no (S : Shape G U a b c d) (F : Facts G U a b c d) :
    idcStarA G U (gamma b d) (delta a b c) = false := by
  change idcStarAN G U (2 + 1) _ _ = false
  simp only [idcStarAN, dropImplied_gamma F, find_none S F, line5A, F.z1, F.z2, F.ck1,
    Bool.and_false, Bool.or_false]
  rfl

/-- The frozen IDC\* of phase 4 says NO too. -/
theorem idcStar_no (S : Shape G U a b c d) (F : Facts G U a b c d) :
    idcStar G U (gamma b d) (delta a b c) = false := by
  change idcStarN G U (2 + 1) _ _ = false
  simp only [idcStarN, find_none S F, F.z2, F.ck1, Bool.and_false, Bool.or_false]

/-- **The query is residual**: line 5 receives it unchanged, and the check fails on both
parts. -/
theorem residual (S : Shape G U a b c d) (F : Facts G U a b c d) :
    Residual G U (line5Pair G U (gamma b d) (delta a b c)).1
      (line5Pair G U (gamma b d) (delta a b c)).2 := by
  have : line5Pair G U (gamma b d) (delta a b c) = (gamma b d, delta a b c) := by
    change line5PairN G U (2 + 1) _ _ = _
    simp only [line5PairN, dropImplied_gamma F, find_none S F]
  rw [this]
  exact ⟨F.ck1, F.ck2⟩

theorem observed_query (S : Shape G U a b c d) : (gamma b d ++ delta a b c).Observed U := by
  have hs : ∀ v, v ∉ U → ∀ n, ∀ u ∈ U, setAt v n u = none :=
    fun v hv n u hu => if_neg fun h : u = v => hv (h ▸ hu)
  intro e he
  simp only [gamma, delta, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨S.dU, hs b S.bU 0⟩
  · exact ⟨S.bU, hs a S.aU 0⟩
  · exact ⟨S.cU, hs a S.aU 0⟩
  · exact ⟨S.cU, hs a S.aU 1⟩

/-- **The query is possible**: some model with a positive observed law gives `γ ∧ δ` a
positive probability, so identifiability is not vacuous. -/
theorem possible (S : Shape G U a b c d) (F : Facts G U a b c d) :
    ∃ (β : V → Type) (_ : ∀ v, Fintype (β v)) (_ : ∀ v, DecidableEq (β v))
      (ι : Interp (gamma b d ++ delta a b c) β) (M : SCM G β),
      (∀ x, M.toCM.marginal Uᶜ x ≠ 0) ∧ prob M ((gamma b d ++ delta a b c).instF ι.val) ≠ 0 := by
  let q := gamma b d ++ delta a b c
  exact ⟨fun _ => Option (Name G U q), fun _ => inferInstance, fun _ => inferInstance,
    nIota G U q, noisyN U 0 ⟨fun v => PMF.pure (nUnit G U q v)⟩,
    marginal_noisy_ne_zero (epsN_ne_zero 0) _,
    prob_noisy_ne_zero S.root (epsN_ne_zero 0) _ (observedA_instF (observed_query S) _)
      (holds_nUnit (observed_query S) F.z2)⟩

end No

/-! ## The two graphs -/

/-- The chain `V0 → V1 → V2 → V3`. -/
def chain : DAG (Fin 4) where
  edge u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3)
  decEdge u v := inferInstanceAs (Decidable
    ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3)))
  rank v := v.val
  rank_strict_mono := by decide

/-- The chain with a latent common cause `4` of `V0` and `V3`. -/
def chain03 : DAG (Fin 5) where
  edge u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ (v = 0 ∨ v = 3))
  decEdge u v := inferInstanceAs (Decidable
    ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ (v = 0 ∨ v = 3))))
  rank v := if v = 4 then 0 else v.val + 1
  rank_strict_mono := by decide

theorem shape_chain : Shape chain ∅ 0 1 2 3 := by constructor <;> decide

theorem shape_chain03 : Shape chain03 {4} 0 1 2 3 := by constructor <;> decide

theorem facts_chain : Facts chain ∅ 0 1 2 3 := by constructor <;> decide +kernel

theorem facts_chain03 : Facts chain03 {4} 0 1 2 3 := by constructor <;> decide +kernel

/-- **On the chain, the amended IDC\* says NO.** -/
theorem idcStarA_chain : idcStarA chain ∅ (gamma 1 3) (delta 0 1 2) = false :=
  idcStarA_no shape_chain facts_chain

/-- **On the chain, the query is residual.** -/
theorem residual_chain : Residual chain ∅ (line5Pair chain ∅ (gamma 1 3) (delta 0 1 2)).1
    (line5Pair chain ∅ (gamma 1 3) (delta 0 1 2)).2 :=
  residual shape_chain facts_chain

/-- **On the chain, the query is identifiable**, for every set of values. -/
theorem identifiable_chain : IdcAll chain ∅ (gamma 1 3) (delta 0 1 2) :=
  identifiable shape_chain (by decide +kernel)

/-- **With `V0 ↔ V3`, the amended IDC\* says NO.** -/
theorem idcStarA_chain03 : idcStarA chain03 {4} (gamma 1 3) (delta 0 1 2) = false :=
  idcStarA_no shape_chain03 facts_chain03

/-- **With `V0 ↔ V3`, the query is residual.** -/
theorem residual_chain03 : Residual chain03 {4} (line5Pair chain03 {4} (gamma 1 3) (delta 0 1 2)).1
    (line5Pair chain03 {4} (gamma 1 3) (delta 0 1 2)).2 :=
  residual shape_chain03 facts_chain03

/-- **With `V0 ↔ V3`, the query is identifiable**, for every set of values. -/
theorem identifiable_chain03 : IdcAll chain03 {4} (gamma 1 3) (delta 0 1 2) :=
  identifiable shape_chain03 (by decide +kernel)

end Examples.RCounter
