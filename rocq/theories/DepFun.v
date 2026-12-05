(* Phase V, unit V5, R3: assignments of values to vertices that each have their own
   value set, as dependent finite functions {dffun forall i, T i}. General facts about
   finite sums and products used by Model.v and Factorization.v: the sum over all
   dependent functions of a product, the update of one coordinate, and the agreement
   of two assignments on a set. These are lemmas of finite combinatorics, not readings
   of a source; DEFINITIONS.md, reading 41, says why assignments are represented this
   way. *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice.
From mathcomp Require Import fintype finfun bigop finset ssralg.

Unset Printing Implicit Defensive.

Import GRing.Theory.
Local Open Scope ring_scope.

(* Iterating a function k > 0 times ends with one application of it. *)
Lemma iter_predS {A : Type} (f : A -> A) (x : A) k :
  (0 < k)%N -> iter k f x = f (iter k.-1 f x).
Proof. by case: k. Qed.

Section Update.
Context {I : finType} {T : I -> finType}.
Implicit Types (f : {dffun forall i : I, T i}).

(* The dependent function f with its value at i0 replaced by t. *)
Definition upd f (i0 : I) (t : T i0) : {dffun forall i : I, T i} :=
  finfun (fun i => if i0 =P i is ReflectT e then ecast j (T j) e t else f i).

Lemma upd_eq f i0 (t : T i0) : upd f i0 t i0 = t.
Proof. by rewrite /upd ffunE; case: eqP => // e; rewrite eq_axiomK. Qed.

Lemma upd_neq f i0 (t : T i0) i : i != i0 -> upd f i0 t i = f i.
Proof.
move=> ne; rewrite /upd ffunE; case: eqP => // e.
by rewrite e eqxx in ne.
Qed.

Lemma upd_upd f i0 (t t' : T i0) : upd (upd f i0 t) i0 t' = upd f i0 t'.
Proof. by apply/ffunP => i; rewrite /upd !ffunE; case: eqP. Qed.

Lemma upd_id f i0 : upd f i0 (f i0) = f.
Proof.
apply/ffunP => i; rewrite /upd ffunE; case: eqP => // e.
by case: i / e.
Qed.

Lemma upd_eqE f i0 (t : T i0) : (upd f i0 t == f) = (f i0 == t).
Proof.
apply/eqP/eqP => [<- | <-]; first by rewrite upd_eq.
exact: upd_id.
Qed.

End Update.

Section Agree.
Context {I : finType} {T : I -> finType}.
Implicit Types (W : {set I}) (a b c : {dffun forall i : I, T i}).

(* Two assignments agree on the set W: they give the same value to every i in W. *)
Definition agree W a b : bool := [forall i in W, a i == b i].

Lemma agree_setT a b : agree setT a b = (a == b).
Proof.
apply/forall_inP/eqP => [H | -> i _]; last exact: eqxx.
by apply/ffunP => i; apply/eqP; exact: H i (in_setT i).
Qed.

Lemma agree0 a b : agree set0 a b.
Proof. by apply/forall_inP => i; rewrite inE. Qed.

Lemma agreeU W1 W2 a b : agree (W1 :|: W2) a b = agree W1 a b && agree W2 a b.
Proof.
apply/forall_inP/andP => [H | [/forall_inP H1 /forall_inP H2] i].
  by split; apply/forall_inP => i iW; apply: H; rewrite inE iW ?orbT.
by rewrite inE => /orP [] iW; [exact: H1 | exact: H2].
Qed.

Lemma agree1 i0 a b : agree [set i0] a b = (a i0 == b i0).
Proof.
apply/forall_inP/idP => [H | H i]; first exact: H i0 (set11 i0).
by rewrite inE => /eqP ->.
Qed.

Lemma agree_sym W a b : agree W a b = agree W b a.
Proof. by rewrite /agree; apply: eq_forallb_in => i _; exact: eq_sym. Qed.

Lemma agree_eqr {W a b c} : agree W a b -> agree W c a = agree W c b.
Proof.
move=> /forall_inP ab; rewrite /agree; apply: eq_forallb_in => i iW.
by rewrite (eqP (ab i iW)).
Qed.

End Agree.

Section Sums.
Variable R : comRingType.

(* The sum over all dependent functions of a product of their coordinates is the
   product of the sums over each coordinate (distributivity, with the dependent
   functions of MathComp's finfun.v reached through its dependent product fprod). *)
Lemma sum_dffun_prod (I : finType) (T : I -> finType) (F : forall i, T i -> R) :
  \sum_(u : {dffun forall i : I, T i}) \prod_(i : I) F i (u i)
    = \prod_(i : I) \sum_(t : T i) F i t.
Proof.
pose P i := [ffun t : T i => F i t].
transitivity (\sum_(f : @fprod I T) \prod_(i in I) P i (f i)).
  rewrite (reindex (@dffun_of_fprod I T)); first exact/onW_bij/dffun_of_fprod_bij.
  apply: eq_bigr => f _; apply: eq_bigr => i _.
  by rewrite /P /dffun_of_fprod !ffunE.
rewrite big_fprod.
transitivity (\prod_(i : I) \sum_(j in tagged_with T i) untag 0 (P i) j).
  by rewrite bigA_distr_big_dep.
apply: eq_bigr => i _; rewrite (big_tag F i).
apply: eq_bigr => j _; rewrite /untag; case: eqP => // e.
by rewrite /P ffunE.
Qed.

Lemma prod_if_forall (I : finType) (P : pred I) (F : I -> R) :
  \prod_(i : I) (if P i then F i else 0)
    = if [forall i, P i] then \prod_(i : I) F i else 0.
Proof.
case: ifP => [/forallP H | /negbT/forallPn [i nPi]].
  by apply: eq_bigr => i _; rewrite H.
by rewrite (bigD1 i) // (negbTE nPi) /= mul0r.
Qed.

Lemma prod_if1 (I : finType) (P b : pred I) :
  \prod_(i | P i) (if b i then 1 else 0) = (if [forall (i | P i), b i] then 1 else 0 : R).
Proof.
case: ifP => [/forall_inP H | /negbT].
  by apply: big1 => i Pi; rewrite (H i Pi).
rewrite negb_forall_in => /exists_inP [i Pi nbi].
by rewrite (bigD1 i) // (negbTE nbi) /= mul0r.
Qed.

Lemma prod_agree (I : finType) (T : I -> finType) (W : {set I})
    (a b : {dffun forall i : I, T i}) :
  \prod_(i | i \in W) (if a i == b i then 1 else 0) = (if agree W a b then 1 else 0 : R).
Proof. exact: prod_if1. Qed.

(* The assignments b that agree with a on A and with c on B, where A and B cover all
   indices: there is one (c on B, a elsewhere) if a and c agree on A ∩ B, none
   otherwise. *)
Lemma sum_merge (I : finType) (T : I -> finType) (A B : {set I})
    (a c : {dffun forall i : I, T i}) (x : R) :
  A :|: B = setT ->
  \sum_(b : {dffun forall i : I, T i} | agree A b a && agree B c b) x
    = if agree (A :&: B) c a then x else 0.
Proof.
move=> AB.
have inAB i : i \notin B -> i \in A.
  by move=> iB; move: (in_setT i); rewrite -AB inE (negbTE iB) orbF.
case: ifP => [/forall_inP H | /negbT].
  pose m : {dffun forall i : I, T i} := finfun (fun i => if i \in B then c i else a i).
  rewrite (big_pred1 m) // => b /=.
  apply/andP/eqP => [[/forall_inP Ha /forall_inP Hc] | ->].
    apply/ffunP => i; rewrite /m ffunE; case: ifP => iB.
      by apply/esym/eqP; exact: Hc i iB.
    by apply/eqP; apply: Ha; exact: inAB (negbT iB).
  split; apply/forall_inP => i iX; rewrite /m ffunE.
    case: ifP => iB; last exact: eqxx.
    by apply: H; rewrite inE iX iB.
  by rewrite iX /= eqxx.
rewrite /agree negb_forall_in => /exists_inP [i iAB ne].
rewrite big_pred0 // => b; apply/negbTE/negP => /andP [/forall_inP Ha /forall_inP Hc].
move: iAB; rewrite inE => /andP [iA iB].
by move: ne; rewrite (eqP (Hc i iB)) (eqP (Ha i iA)) eqxx.
Qed.

End Sums.
