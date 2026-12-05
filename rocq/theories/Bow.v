(* Phase V, unit V5, R4: the bow graph of SP08 Fig. 1 (a), and the non-identifiability of
   P(y | do(x)) in it: SP08 Theorem 10, p. 1949, with the proof of p. 1967 made positive
   as that proof says; SP06 Lemma 1, p. 3.
   Sources: rocq/SOURCES.md, section R4.4; readings in rocq/DEFINITIONS.md (19, 48). *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq path choice.
From mathcomp Require Import fintype fingraph finfun finset bigop ssralg ssrnum order.
From PearlRocq Require Import Graph DepFun Model Identifiable.

Unset Printing Implicit Defensive.

(* ---------------------------------------------------------------------------- *)
(* The graph.                                                                   *)

(* A graph whose edges all go from a smaller to a larger vertex has no directed cycle. *)
Lemma acyclic_rank {n} (G : graph n) :
  (forall a b, edge G a b -> (a < b)%N) -> acyclic G.
Proof.
move=> H v p; apply/negP => /and3P [P _ E].
suff: (v <= last v p)%N by rewrite leqNgt (H _ _ E) /=.
clear E; elim: p v P => [|w p IH] v /=; first by move=> _; exact: leqnn.
by move=> /andP [vw P]; exact: leq_trans (ltnW (H _ _ vw)) (IH w P).
Qed.

(* The vertices of the bow: the latent U and the observed X and Y (reading 48). *)
Definition vU : 'I_3 := @Ordinal 3 0 isT.
Definition vX : 'I_3 := @Ordinal 3 1 isT.
Definition vY : 'I_3 := @Ordinal 3 2 isT.

Lemma vUX : (vU == vX) = false. Proof. reflexivity. Qed.
Lemma vXU : (vX == vU) = false. Proof. reflexivity. Qed.
Lemma vYX : (vY == vX) = false. Proof. reflexivity. Qed.
Lemma vYU : (vY == vU) = false. Proof. reflexivity. Qed.

Lemma bow_cases (v : 'I_3) : [\/ v = vU, v = vX | v = vY].
Proof.
case: v => [[|[|[|m]]] Hm].
- by constructor 1; apply: val_inj.
- by constructor 2; apply: val_inj.
- by constructor 3; apply: val_inj.
- by exfalso; rewrite !ltnS ltn0 in Hm.
Qed.

(* The bow arc graph, SP08 p. 1949: "The simplest such graph, known as the bow arc graph
   due to its shape, is shown in Fig. 1 (a)": X → Y and the arc X ↔ Y. As a
   hidden-variable DAG (RERS p. 344; reading 48): U → X, U → Y, X → Y, with U latent.
   The edges are written by vertex numbers: U = 0 points to every other vertex, and
   X = 1 points to Y = 2. *)
Definition bow_edge (a b : 'I_3) : bool :=
  ((nat_of_ord a == 0%N) && (nat_of_ord b != 0%N))
  || ((nat_of_ord a == 1%N) && (1 < b)%N).

Definition bow : graph 3 := Graph bow_edge [set vU].

Lemma bow_edge_lt (a b : 'I_3) : bow_edge a b -> (a < b)%N.
Proof. by rewrite /bow_edge => /orP [] /andP [/eqP -> H] //; rewrite lt0n. Qed.

Theorem bow_acyclic : acyclic bow.
Proof. by apply: acyclic_rank; exact: bow_edge_lt. Qed.

Lemma bow_latent : latent bow = [set vU]. Proof. by []. Qed.
Lemma bow_observed : observed bow = ~: [set vU]. Proof. by []. Qed.

Lemma bow_vU_latent : (vU \in observed bow) = false.
Proof. by rewrite bow_observed !inE eqxx. Qed.

Theorem bow_latent_exogenous : latent_exogenous bow.
Proof.
apply/forall_inP => l; rewrite bow_latent in_set1 => /eqP ->.
apply/eqP/setP => w; rewrite in_pa in_set0.
by case: (bow_cases w) => ->.
Qed.

Lemma bow_X_observed : [set vX] \subset observed bow.
Proof. by rewrite sub1set bow_observed !inE vXU. Qed.

Lemma bow_Y_observed : [set vY] \subset observed bow.
Proof. by rewrite sub1set bow_observed !inE vYU. Qed.

(* ---------------------------------------------------------------------------- *)
(* The two models.                                                              *)

(* The functions of the two models of SP08 p. 1967, made positive (reading 19). Every
   vertex has a boolean background variable e. U = e (U is a fair coin); X = U
   ("f_X(u) = u"); Y = e || k && (U ⊕ X): with its fair coin e = true, f_Y returns 1
   ("return 1 half the time"), otherwise the value of the unmodified model, U ⊕ X in M¹
   (k = true) and 0 in M² (k = false). *)
Definition bow_mech (k : bool) (v : 'I_3) (a : {ffun 'I_3 -> bool}) (e : bool) : bool :=
  match nat_of_ord v with
  | 0 => e
  | 1 => a vU
  | _ => e || k && (a vU (+) a vX)
  end.

Lemma bow_mech_local k v (a b : {ffun 'I_3 -> bool}) (e : bool) :
  (forall w, w \in pa bow v -> a w = b w) -> bow_mech k v a e = bow_mech k v b e.
Proof.
case: v => [[|[|m]] Hm] H; rewrite /bow_mech /=.
- by [].
- by apply: H; rewrite in_pa.
- have pU : vU \in pa bow (Ordinal Hm) by rewrite in_pa.
  have pX : vX \in pa bow (Ordinal Hm) by rewrite in_pa.
  by rewrite (H vU pU) (H vX pX).
Qed.

Lemma bool_card_gt0 : (0 < #|(bool : finType)|)%N.
Proof. by apply/card_gt0P; exists true. Qed.

(* Three boolean facts used for the events of the interventional laws. *)
Lemma bow_bool_sub {b c e : bool} :
  e = false -> (b || true && c) == e -> (b || false && c) == e.
Proof. by move=> ->; case: b. Qed.

Lemma bow_bool_in {b c e : bool} : b = false -> e = false -> (b || false && c) == e.
Proof. by move=> -> ->. Qed.

Lemma bow_bool_out {b c d e : bool} :
  b = false -> c = ~~ d -> e = false -> ~~ ((b || true && (c (+) d)) == e).
Proof. by move=> -> -> ->; case: d. Qed.

Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section BowModels.
Variable R : numFieldType.

(* The law of a fair coin: SP08 p. 1967, "U is a fair coin". *)
Definition half : R := (2%:R)^-1.

Lemma half_gt0 : 0 < half.
Proof. by rewrite /half invr_gt0 ltr0n. Qed.

Lemma half_ge0 : 0 <= half.
Proof. by rewrite /half invr_ge0 ler0n. Qed.

Lemma half_half : half + half = 1.
Proof. by rewrite /half -mulr2n -mulr_natr mulVf // pnatr_eq0. Qed.

Lemma half_sum1 : \sum_(e : bool) half = 1.
Proof. rewrite big_bool; exact: half_half. Qed.

(* The models M¹ (k = true) and M² (k = false) of SP08 p. 1967, made positive: "all 3
   variables are boolean, U is a fair coin, and f_X(u) = u"; every background variable
   is a fair coin. *)
Definition bow_model (k : bool) : pcm R bow :=
  PCM (fun _ => (bool : finType)) (fun _ => bool_card_gt0)
      (fun _ => (bool : finType)) (fun _ _ => half) (fun _ _ => half_ge0)
      (fun _ => half_sum1) (bow_mech k) (bow_mech_local k).

Lemma mechU k (a : assignment (bow_model k)) e : mech (bow_model k) vU a e = e.
Proof. reflexivity. Qed.

Lemma mechX k (a : assignment (bow_model k)) e : mech (bow_model k) vX a e = a vU.
Proof. reflexivity. Qed.

Lemma mechY k (a : assignment (bow_model k)) e :
  mech (bow_model k) vY a e = e || k && (a vU (+) a vX).
Proof. reflexivity. Qed.

(* The solution without intervention: U = X = u_U and Y = u_Y in both models. *)
Lemma bow_solU k u : sol (bow_model k) u vU = u vU.
Proof. by rewrite (sol_eq _ _ vU bow_acyclic) mechU. Qed.

Lemma bow_solX k u : sol (bow_model k) u vX = u vU.
Proof. by rewrite (sol_eq _ _ vX bow_acyclic) mechX bow_solU. Qed.

Lemma bow_solY k u : sol (bow_model k) u vY = u vY.
Proof.
by rewrite (sol_eq _ _ vY bow_acyclic) mechY bow_solU bow_solX addbb andbF orbF.
Qed.

(* The solution under do(X = x). *)
Lemma bow_do_solU k (x : assignment (bow_model k)) u :
  sol (submodel (bow_model k) [set vX] x) u vU = u vU.
Proof.
by rewrite (sol_eq _ _ vU bow_acyclic) mech_submodel in_set1 vUX mechU.
Qed.

Lemma bow_do_solX k (x : assignment (bow_model k)) u :
  sol (submodel (bow_model k) [set vX] x) u vX = x vX.
Proof. by apply: sol_submodel_in; exact: set11. Qed.

Lemma bow_do_solY k (x : assignment (bow_model k)) u :
  sol (submodel (bow_model k) [set vX] x) u vY = u vY || k && (u vU (+) x vX).
Proof.
rewrite (sol_eq _ _ vY bow_acyclic) mech_submodel in_set1 vYX mechY.
by rewrite bow_do_solU bow_do_solX.
Qed.

Lemma bow_do_event k (x y : assignment (bow_model k))
    (u : background (submodel (bow_model k) [set vX] x)) :
  agree [set vY] (sol (submodel (bow_model k) [set vX] x) u) y
    = ((u vY || k && (u vU (+) x vX)) == y vY).
Proof. by rewrite agree1 bow_do_solY. Qed.

Lemma bow_Pu_gt0 k u : 0 < Pu (bow_model k) u.
Proof. by rewrite /Pu; apply: prodr_gt0 => v _; exact: half_gt0. Qed.

Lemma bow_do_Pu_gt0 k X (x : assignment (bow_model k)) u :
  0 < Pu (submodel (bow_model k) X x) u.
Proof. by rewrite /Pu; apply: prodr_gt0 => v _; exact: half_gt0. Qed.

(* Two facts about sums of positive terms. *)
Lemma sum_gt0_at {I : finType} {P : pred I} {F : I -> R} {i0 : I} :
  (forall i, 0 <= F i) -> P i0 -> 0 < F i0 -> 0 < \sum_(i | P i) F i.
Proof.
move=> F0 Pi0 Fi0; rewrite (bigD1 i0) //=.
eapply Order.POrderTheory.lt_le_trans; first exact: Fi0.
by rewrite lerDl; apply: sumr_ge0 => i _; exact: F0.
Qed.

Lemma sum_lt_at {I : finType} {P Q : pred I} {F : I -> R} {i0 : I} :
  (forall i, 0 <= F i) -> (forall i, P i -> Q i) -> Q i0 -> ~~ P i0 -> 0 < F i0 ->
  \sum_(i | P i) F i < \sum_(i | Q i) F i.
Proof.
move=> F0 PQ Qi0 Pi0 Fi0.
rewrite [X in _ < X](bigID P) /=.
have -> : \sum_(i | Q i && P i) F i = \sum_(i | P i) F i.
  apply: eq_bigl => i; apply/andP/idP => [[] // | Pi].
  by split=> //; exact: PQ i Pi.
rewrite ltrDl; apply: (sum_gt0_at F0 _ Fi0).
by apply/andP; split.
Qed.

(* ---------------------------------------------------------------------------- *)
(* The theorems.                                                                *)

(* SP08 p. 1967: "P¹(X, Y) = P²(X, Y)". In both models X = u_U and Y = u_Y. *)
Theorem bow_same_observed_law (a : assignment (bow_model true)) :
  observed_law (bow_model true) a = observed_law (bow_model false) a.
Proof.
rewrite /observed_law /prob; apply: eq_bigl => u; cbv beta.
rewrite /agree; apply: eq_forallb_in => v _; cbv beta.
by case: (bow_cases v) => ->; rewrite ?bow_solU ?bow_solX ?bow_solY.
Qed.

(* The observed law is positive (each of the four values of (X, Y) has probability 1/4). *)
Theorem bow_positive k : positive_law (bow_model k).
Proof.
move=> a; rewrite /observed_law /prob.
pose u0 : background (bow_model k) := finfun (fun v => if v == vU then a vX else a vY).
have u0U : u0 vU = a vX by rewrite /u0 ffunE eqxx.
have u0Y : u0 vY = a vY by rewrite /u0 ffunE vYU.
apply: (sum_gt0_at (i0 := u0)).
- by move=> u; exact: Pu_ge0.
- cbv beta; apply/forall_inP => v; case: (bow_cases v) => ->.
  + by rewrite bow_vU_latent.
  + by move=> _; rewrite bow_solX u0U eqxx.
  + by move=> _; rewrite bow_solY u0Y eqxx.
- exact: bow_Pu_gt0.
Qed.

(* SP08 p. 1967: "P²_x(Y = 0) = 1 ≠ P¹_x(Y = 0) = 0.5", in the positive models: under
   do(X = x), Y = 0 has probability 1/4 in M¹ (u_Y = 0 and u_U = x) and 1/2 in M²
   (u_Y = 0). The Rocq statement: the first is strictly smaller. *)
Theorem bow_effects_differ (x y : assignment (bow_model true)) : y vY = false ->
  Pdo (bow_model true) [set vX] x [set vY] y < Pdo (bow_model false) [set vX] x [set vY] y.
Proof.
move=> y0; rewrite /Pdo /prob.
pose u0 : background (submodel (bow_model true) [set vX] x) :=
  finfun (fun v => if v == vU then ~~ x vX else false).
have u0U : u0 vU = ~~ x vX by rewrite /u0 ffunE eqxx.
have u0Y : u0 vY = false by rewrite /u0 ffunE vYU.
apply: (sum_lt_at (i0 := u0)).
- by move=> u; exact: Pu_ge0.
- by move=> u; cbv beta; rewrite !bow_do_event; exact: bow_bool_sub y0.
- by cbv beta; rewrite bow_do_event; exact: bow_bool_in u0Y y0.
- by cbv beta; rewrite bow_do_event; exact: bow_bool_out u0Y u0U y0.
- exact: bow_do_Pu_gt0.
Qed.

(* SP08 Theorem 10, p. 1949: "P(v), G ⊬_id P(y|do(x)) in G shown in Fig. 1 (a)", by
   SP08 Corollary 3, p. 1945 ("Assume there exist M¹, M² ∈ M that share objects θ, while
   φ in M¹ is different from φ in M²"), for every number field R. *)
Theorem bow_not_identifiable : ~ Identifiable R bow [set vX] [set vY].
Proof.
move=> H.
pose E : same_observed_values (bow_model true) (bow_model false) := fun v _ => erefl.
have Hlaw : forall a1 a2, corresp E a1 a2 ->
    observed_law (bow_model true) a1 = observed_law (bow_model false) a2.
  move=> a1 a2 C; rewrite bow_same_observed_law /observed_law.
  by apply: prob_agree; apply/forall_inP => v h; apply/eqP; exact: C v h.
pose z : assignment (bow_model true) := finfun (fun _ => false).
have z0 : z vY = false by rewrite /z ffunE.
have Cz : corresp E z z by move=> v h.
have Hlt := bow_effects_differ z z z0.
have Heq := H bow_acyclic bow_latent_exogenous bow_X_observed bow_Y_observed _ _ E
  (bow_positive true) (bow_positive false) Hlaw z z z z Cz Cz.
by move: Hlt; rewrite Heq Order.POrderTheory.ltxx.
Qed.

End BowModels.
