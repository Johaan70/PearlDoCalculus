(* Phase V, unit V5, R5b: two models on one graph whose observed value sets are
   identified (R4's `same_observed_values`, reading 47) and whose observed laws agree at
   corresponding assignments have the same marginals P(w) and the same conditionals
   P(y | z) on observed vertices, at corresponding assignments. This is the sense in
   which "Q depends on P only" (Pearl09 Def. 2, p. 109) once Q is written with marginals
   and conditionals of P. The lemmas are consequences of R3's and R4's definitions, not
   readings of a source; DEFINITIONS.md, readings 47 and 52, says why they are needed. *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq path choice.
From mathcomp Require Import fintype fingraph finfun finset bigop ssralg ssrnum.
From PearlRocq Require Import Graph DepFun Model Identifiable.

Unset Printing Implicit Defensive.

Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(* ---------------------------------------------------------------------------- *)
(* Casts and sums.                                                              *)

Lemma vcastK {A B : finType} (e : A = B) (t : A) : vcast (esym e) (vcast e t) = t.
Proof. by destruct e. Qed.

Lemma vcastKV {A B : finType} (e : A = B) (t : B) : vcast e (vcast (esym e) t) = t.
Proof. by destruct e. Qed.

Section Sums.
Context {R : numFieldType}.

(* A sum over the values of A is a sum over the values of B, along A = B. *)
Lemma sum_vcast {A B : finType} (e : A = B) (F : A -> R) (F' : B -> R) :
  (forall t, F t = F' (vcast e t)) -> \sum_(t : A) F t = \sum_(t : B) F' t.
Proof. destruct e; move=> H; apply: eq_bigr => t _; exact: H. Qed.

(* Reindexing a sum along two maps that are inverse to each other on the two domains
   of summation. *)
Lemma sum_reindex {I J : finType} (P : pred I) (Q : pred J) (f : I -> J) (g : J -> I)
    (F : I -> R) (F' : J -> R) :
  (forall i, P i -> Q (f i)) -> (forall j, Q j -> P (g j)) ->
  (forall i, P i -> g (f i) = i) -> (forall j, Q j -> f (g j) = j) ->
  (forall j, Q j -> F (g j) = F' j) ->
  \sum_(i | P i) F i = \sum_(j | Q j) F' j.
Proof.
move=> PQ QP gf fg FF.
have E j : (P (g j) && (f (g j) == j)) = Q j.
  apply/andP/idP => [[Pgj /eqP <-] | Qj]; first exact: PQ.
  by split; [exact: QP | rewrite fg ?eqxx].
rewrite (reindex_onto g f gf).
apply: eq_big => [j | j Hj]; first exact: E.
by apply: FF; rewrite -E.
Qed.

End Sums.

(* ---------------------------------------------------------------------------- *)
(* Corresponding assignments.                                                   *)

Section Transport.
Context {R : numFieldType} {n : nat} {G : graph n}.

Lemma not_observed (v : 'I_n) : (v \notin observed G) = (v \in latent G).
Proof. by rewrite /observed in_setC negbK. Qed.

(* The observed laws of M1 and M2 agree at corresponding assignments: Pearl09 Def. 2,
   p. 109, "P(M_1) = P(M_2)", read as in reading 47. It is the hypothesis on the laws in
   R4's `Identifiable`, given a name. *)
Definition same_observed_law {M1 M2 : pcm R G} (E : same_observed_values M1 M2) : Prop :=
  forall a1 a2, corresp E a1 a2 -> observed_law M1 a1 = observed_law M2 a2.

(* The identification E read from M2 to M1 (reading 47). *)
Definition same_observed_values_sym {M1 M2 : pcm R G} (E : same_observed_values M1 M2) :
    same_observed_values M2 M1 :=
  fun v h => esym (E v h).

Lemma corresp_sym {M1 M2 : pcm R G} {E : same_observed_values M1 M2} {a1 a2} :
  corresp E a1 a2 -> corresp (same_observed_values_sym E) a2 a1.
Proof. by move=> H v h; rewrite -(H v h); exact: vcastK. Qed.

(* Updating one observed vertex with corresponding values keeps the correspondence. *)
Lemma corresp_upd {M1 M2 : pcm R G} {E : same_observed_values M1 M2} {a1 a2}
    (v : 'I_n) (h : v \in observed G) (t : value M1 v) :
  corresp E a1 a2 -> corresp E (upd a1 v t) (upd a2 v (vcast (E v h) t)).
Proof.
move=> Ha w hw; case: (eqVneq w v) => [ewv | ne].
  by subst w; rewrite !upd_eq (bool_irrelevance hw h).
by rewrite !upd_neq //; exact: (Ha w hw).
Qed.

(* The assignment of M2 that corresponds to b1 on the observed vertices and equals a2
   on the latent ones. *)
Definition transport {M1 M2 : pcm R G} (E : same_observed_values M1 M2)
    (a2 : assignment M2) (b1 : assignment M1) : assignment M2 :=
  finfun (fun v => if (v \in observed G) =P true is ReflectT h then vcast (E v h) (b1 v)
                   else a2 v).

Lemma transport_obs {M1 M2 : pcm R G} (E : same_observed_values M1 M2) a2 b1 v
    (h : v \in observed G) : transport E a2 b1 v = vcast (E v h) (b1 v).
Proof.
rewrite /transport ffunE; case: eqP => [h' | nh]; last by case: (nh h).
by rewrite (bool_irrelevance h' h).
Qed.

Lemma transport_lat {M1 M2 : pcm R G} (E : same_observed_values M1 M2) a2 b1 v :
  v \notin observed G -> transport E a2 b1 v = a2 v.
Proof.
move=> nv; rewrite /transport ffunE; case: eqP => // h.
by rewrite h in nv.
Qed.

Lemma corresp_transport {M1 M2 : pcm R G} (E : same_observed_values M1 M2) a2 b1 :
  corresp E b1 (transport E a2 b1).
Proof. by move=> v h; rewrite (transport_obs E a2 b1 v h). Qed.

Lemma corresp_transport_sym {M1 M2 : pcm R G} (E : same_observed_values M1 M2) a1 b2 :
  corresp E (transport (same_observed_values_sym E) a1 b2) b2.
Proof. by move=> v h; rewrite (transport_obs _ a1 b2 v h); exact: vcastKV. Qed.

Lemma transport_agree {M1 M2 : pcm R G} {E : same_observed_values M1 M2}
    {D : {set 'I_n}} {a1 : assignment M1} {a2 : assignment M2} {b1 : assignment M1} :
  corresp E a1 a2 -> agree D b1 a1 -> agree D (transport E a2 b1) a2.
Proof.
move=> Ha /forall_inP Hb; apply/forall_inP => v vD.
case: (boolP (v \in observed G)) => [h | nh].
  by rewrite (transport_obs E a2 b1 v h) (eqP (Hb v vD)) (Ha v h) eqxx.
by rewrite (transport_lat E a2 b1 v nh) eqxx.
Qed.

Lemma transport_K {M1 M2 : pcm R G} {E : same_observed_values M1 M2}
    {D : {set 'I_n}} {a1 : assignment M1} {a2 : assignment M2} {b1 : assignment M1} :
  latent G \subset D -> agree D b1 a1 ->
  transport (same_observed_values_sym E) a1 (transport E a2 b1) = b1.
Proof.
move=> LD /forall_inP Hb; apply/ffunP => v.
case: (boolP (v \in observed G)) => [h | nh].
  by rewrite (transport_obs _ _ _ v h) (transport_obs E a2 b1 v h); exact: vcastK.
have vL : v \in latent G by rewrite -not_observed.
by rewrite (transport_lat _ _ _ v nh) (eqP (Hb v (subsetP LD v vL))).
Qed.

Lemma transport_KV {M1 M2 : pcm R G} {E : same_observed_values M1 M2}
    {D : {set 'I_n}} {a1 : assignment M1} {a2 : assignment M2} {b2 : assignment M2} :
  latent G \subset D -> agree D b2 a2 ->
  transport E a2 (transport (same_observed_values_sym E) a1 b2) = b2.
Proof.
move=> LD /forall_inP Hb; apply/ffunP => v.
case: (boolP (v \in observed G)) => [h | nh].
  by rewrite (transport_obs E a2 _ v h) (transport_obs _ a1 b2 v h); exact: vcastKV.
have vL : v \in latent G by rewrite -not_observed.
by rewrite (transport_lat _ _ _ v nh) (eqP (Hb v (subsetP LD v vL))).
Qed.

(* A sum over the values of some observed vertices (the assignments that agree with a1
   on D, D containing every latent vertex; reading 41) is the same in M1 and in M2, at
   corresponding a1, a2, for summands that agree at corresponding assignments. *)
Theorem sum_corresp {M1 M2 : pcm R G} (E : same_observed_values M1 M2)
    (D : {set 'I_n}) (a1 : assignment M1) (a2 : assignment M2)
    (F1 : assignment M1 -> R) (F2 : assignment M2 -> R) :
  corresp E a1 a2 -> latent G \subset D ->
  (forall b1 b2, corresp E b1 b2 -> F1 b1 = F2 b2) ->
  \sum_(b1 | agree D b1 a1) F1 b1 = \sum_(b2 | agree D b2 a2) F2 b2.
Proof.
move=> Ha LD HF.
apply: (sum_reindex _ _ (transport E a2) (transport (same_observed_values_sym E) a1)).
- by move=> b1 Hb; exact: transport_agree Ha Hb.
- by move=> b2 Hb; exact: transport_agree (corresp_sym Ha) Hb.
- by move=> b1 Hb; exact: transport_K LD Hb.
- by move=> b2 Hb; exact: transport_KV LD Hb.
- by move=> b2 _; apply: HF; exact: corresp_transport_sym.
Qed.

(* Equal observed laws give equal marginals P(w) on every set W of observed vertices
   (SP08 p. 1944, P(γ) as a marginal of P(v)), at corresponding assignments. *)
Theorem prob_corresp {M1 M2 : pcm R G} {E : same_observed_values M1 M2}
    (W : {set 'I_n}) (a1 : assignment M1) (a2 : assignment M2) :
  same_observed_law E -> W \subset observed G -> corresp E a1 a2 ->
  prob M1 W a1 = prob M2 W a2.
Proof.
move=> HP sub Ha.
rewrite -(prob_marginal_sub M1 (observed G) W a1 sub).
rewrite -(prob_marginal_sub M2 (observed G) W a2 sub).
apply: (sum_corresp E _ a1 a2 _ _ Ha) => [| b1 b2 Hb]; last exact: (HP b1 b2 Hb).
by apply/subsetP => v vL; rewrite /observed !inE vL /= ?andbF.
Qed.

(* ... and equal conditionals P(y | z) = P(y, z) / P(z) (SP08 p. 1953, reading 15). *)
Theorem cond_corresp {M1 M2 : pcm R G} {E : same_observed_values M1 M2}
    (Y Z : {set 'I_n}) (a1 : assignment M1) (a2 : assignment M2) :
  same_observed_law E -> Y :|: Z \subset observed G -> Z \subset observed G ->
  corresp E a1 a2 -> cond M1 Y Z a1 = cond M2 Y Z a2.
Proof.
move=> HP YZ Zo Ha.
by rewrite /cond (prob_corresp _ _ _ HP YZ Ha) (prob_corresp _ _ _ HP Zo Ha).
Qed.

End Transport.
