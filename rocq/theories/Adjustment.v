(* Phase V, unit V5, R5: general lemmas used by the back-door and front-door formulas:
   sums over the values of some vertices, the locality and the normalization of the
   kernels, the positivity of the marginals of a positive law, and P_x(y) as a sum of
   truncated products. They are consequences of R3's and R4's definitions and theorems,
   not readings of a source; DEFINITIONS.md, readings 41 and 49, says how sums over the
   values of a vertex are written. *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq path choice.
From mathcomp Require Import fintype fingraph finfun finset bigop ssralg ssrnum order.
From PearlRocq Require Import Graph DepFun Model Factorization Identifiable.

Unset Printing Implicit Defensive.

Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(* ---------------------------------------------------------------------------- *)
(* Sums over assignments.                                                        *)

Section Sums.
Context {R : numFieldType} {I : finType} {T : I -> finType}.

(* Agreement on a set implies agreement on every subset. *)
Lemma agree_sub {W W' : {set I}} {a b : {dffun forall i : I, T i}} :
  W \subset W' -> agree W' a b -> agree W a b.
Proof.
move=> /subsetP sub /forall_inP H; apply/forall_inP => i iW.
exact: H i (sub i iW).
Qed.

(* A sum over the assignments that agree with a outside D (a sum over the values of
   the vertices of D, reading 41) is a sum over the values t of one vertex v of D,
   followed by a sum over the values of the other vertices of D, around the
   assignment a with its value at v replaced by t. *)
Lemma sum_peel (D : {set I}) (v : I) (a : {dffun forall i : I, T i})
    (F : {dffun forall i : I, T i} -> R) : v \in D ->
  \sum_(b | agree (~: D) b a) F b
    = \sum_(t : T v) \sum_(b | agree (~: (D :\ v)) b (upd a v t)) F b.
Proof.
move=> vD.
have sub : ~: D \subset ~: (D :\ v) by rewrite setCS subD1set.
have vin : v \in ~: (D :\ v) by rewrite !inE eqxx.
rewrite (partition_big (fun b : {dffun forall i : I, T i} => b v) xpredT) //.
apply: eq_bigr => t _; apply: eq_bigl => b; cbv beta.
apply/andP/forall_inP => [[/forall_inP H /eqP bv] i iD | H].
  case: (eqVneq i v) => [-> | iv]; first by rewrite upd_eq bv eqxx.
  rewrite (upd_neq a v t i iv); apply: H.
  by move: iD; rewrite !inE iv.
split; last by move: (H v vin); rewrite upd_eq.
apply/forall_inP => i iD.
have iv : i != v by apply: (contraTneq _ iD) => ->; rewrite inE negbK.
by rewrite -(upd_neq a v t i iv); apply: H; exact: (subsetP sub i iD).
Qed.

(* The sum over the values of a single vertex v. *)
Lemma sum_agree1 (v : I) (a : {dffun forall i : I, T i})
    (F : {dffun forall i : I, T i} -> R) :
  \sum_(b | agree (~: [set v]) b a) F b = \sum_(t : T v) F (upd a v t).
Proof.
rewrite (sum_peel [set v] v a F (set11 v)); apply: eq_bigr => t _; cbv beta.
rewrite setDv setC0 (big_pred1 (upd a v t)) // => b.
exact: agree_setT.
Qed.

(* A sum of non-negative terms grows with its domain. *)
Lemma sum_le_sub {J : finType} (P Q : pred J) (F : J -> R) :
  (forall j, 0 <= F j) -> (forall j, P j -> Q j) ->
  \sum_(j | P j) F j <= \sum_(j | Q j) F j.
Proof.
move=> F0 PQ; rewrite [X in _ <= X](bigID P) /=.
have -> : \sum_(j | Q j && P j) F j = \sum_(j | P j) F j.
  apply: eq_bigl => j; apply/andP/idP => [[] // | Pj].
  by split=> //; exact: PQ j Pj.
by rewrite lerDl; apply: sumr_ge0 => j _; exact: F0.
Qed.

(* k s / (k p) · p = s, for k, p nonzero. *)
Lemma div_cancel (k s p : R) : k != 0 -> p != 0 -> k * s / (k * p) * p = s.
Proof. by move=> k0 p0; rewrite invfM mulrA [k * s]mulrC mulfK // divfK. Qed.

End Sums.

(* ---------------------------------------------------------------------------- *)
(* Kernels, positivity, interventions.                                          *)

Section Kernels.
Context {R : numFieldType} {n : nat} {G : graph n}.
Implicit Types (M : pcm R G) (D W X Y : {set 'I_n}).

(* The kernel of v reads only the values of v and of its parents. *)
Lemma kernel_local M v (a b : assignment M) :
  agree ([set v] :|: pa G v) a b -> kernel M v a = kernel M v b.
Proof.
rewrite agreeU agree1 => /andP [/eqP ab /forall_inP H].
rewrite /kernel ab; apply: eq_bigl => e; cbv beta.
by rewrite (mech_local M v a b e) // => w wpa; apply/eqP; exact: H w wpa.
Qed.

(* So it does not change when only the values of vertices of D change, if neither v
   nor its parents are in D. *)
Lemma kernel_off {M v D} {a b : assignment M} :
  [set v] :|: pa G v \subset ~: D -> agree (~: D) a b -> kernel M v a = kernel M v b.
Proof. by move=> sub H; apply: kernel_local; exact: agree_sub sub H. Qed.

(* For fixed parent values, the kernel of v is a probability law on the values of v
   (Pearl09 p. 110: the factors of eq. (15) are conditional probabilities). *)
Theorem kernel_sum1 M v (a : assignment M) : acyclic G ->
  \sum_(t : value M v) kernel M v (upd a v t) = 1.
Proof.
move=> AG.
have E t : kernel M v (upd a v t) = \sum_(e | mech M v a e == t) bg_law M v e.
  rewrite /kernel upd_eq; apply: eq_bigl => e; cbv beta.
  rewrite (mech_local M v (upd a v t) a e) // => w wpa.
  rewrite upd_neq //.
  by apply: (contraTneq _ wpa) => ->; rewrite in_pa; exact: acyclic_irrefl AG v.
rewrite (eq_bigr _ (fun t _ => E t)) -(bg_law_sum1 M v).
rewrite [RHS](partition_big (mech M v a) xpredT) //.
by apply: eq_bigr => t _; apply: eq_bigl => e.
Qed.

Lemma sum_kernel1 M v (a : assignment M) : acyclic G ->
  \sum_(b | agree (~: [set v]) b a) kernel M v b = 1.
Proof. by move=> AG; rewrite (sum_agree1 v a); cbv beta; rewrite kernel_sum1. Qed.

(* Under a positive observed law, every event on observed vertices has positive
   probability (reading 18). *)
Theorem positive_prob {M W} {a : assignment M} :
  positive_law M -> W \subset observed G -> 0 < prob M W a.
Proof.
move=> P sub.
eapply Order.POrderTheory.lt_le_trans; first exact: (P a).
rewrite /observed_law /prob; apply: sum_le_sub => [u | u]; first exact: Pu_ge0.
exact: agree_sub sub.
Qed.

(* P_x(y) as the sum, over the assignments a with a_Y = y and a_X = x, of the
   truncated product of eq. (17) (Pearl09 Corollary 1; R3's truncated_factorization). *)
Theorem Pdo_truncated M X Y (x y : assignment M) : acyclic G ->
  Pdo M X x Y y
    = \sum_(b : assignment M | agree Y b y && agree X b x)
        \prod_(v | v \notin X) kernel M v b.
Proof.
move=> AG.
have -> : Pdo M X x Y y = \sum_(b : assignment M | agree Y b y) joint (submodel M X x) b.
  exact: prob_marginal.
rewrite big_mkcondr; apply: eq_bigr => b _.
exact: (truncated_factorization M X x b AG).
Qed.

(* P_x(y) depends only on the values of x on X and of y on Y (Pearl09 eq. (7),
   reading 46). *)
Theorem Pdo_agree M X Y (x x' y y' : assignment M) : acyclic G ->
  agree X x x' -> agree Y y y' -> Pdo M X x Y y = Pdo M X x' Y y'.
Proof.
move=> AG xx yy; rewrite !Pdo_truncated //.
by apply: eq_bigl => b; cbv beta; rewrite (agree_eqr xx) (agree_eqr yy).
Qed.

End Kernels.
