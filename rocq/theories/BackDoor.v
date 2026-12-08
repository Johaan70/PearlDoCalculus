(* Phase V, unit V5, R5: the back-door graph Z → X, Z → Y, X → Y (all observed), the
   back-door criterion for {Z} in it, and the back-door (adjustment) formula, Pearl09
   eq. (25), in every model on it with a positive observed law.
   Sources: rocq/SOURCES.md, sections R5.2-R5.4; readings in rocq/DEFINITIONS.md
   (20, 21, 49, 50). *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq path choice.
From mathcomp Require Import fintype fingraph finfun finset bigop ssralg ssrnum order.
From PearlRocq Require Import Graph DSep DSepCheck DepFun Model Factorization.
From PearlRocq Require Import Identifiable Bow Criteria Adjustment.

Unset Printing Implicit Defensive.

(* ---------------------------------------------------------------------------- *)
(* The graph.                                                                   *)

(* The vertices: Z = 0, X = 1, Y = 2 (reading 50). *)
Definition bZ : 'I_3 := @Ordinal 3 0 isT.
Definition bX : 'I_3 := @Ordinal 3 1 isT.
Definition bY : 'I_3 := @Ordinal 3 2 isT.

Lemma bd_cases (v : 'I_3) : [\/ v = bZ, v = bX | v = bY].
Proof.
case: v => [[|[|[|m]]] Hm].
- by constructor 1; apply: val_inj.
- by constructor 2; apply: val_inj.
- by constructor 3; apply: val_inj.
- by exfalso; rewrite !ltnS ltn0 in Hm.
Qed.

(* The back-door graph: Pearl09 eq. (24), p. 113, "P(Y = y|do(X = x)) = ∑_t P(y|t, x)P(t)
   where T is the set of direct causes of X (also called “parents”) in the graph", for a
   Markovian graph with the single parent Z of X, which is also a parent of Y; SP08
   Fig. 2 (c), (d) without their bidirected arcs (reading 50). No latent vertex. *)
Definition bd_edge (a b : 'I_3) : bool :=
  (nat_of_ord a, nat_of_ord b) \in [:: (0, 1); (0, 2); (1, 2)].

Definition bdG : graph 3 := Graph bd_edge set0.

Lemma bd_edge_lt (a b : 'I_3) : bd_edge a b -> (a < b)%N.
Proof. by apply/implyP; case: (bd_cases a) => ->; case: (bd_cases b) => ->. Qed.

Theorem bdG_acyclic : acyclic bdG.
Proof. by apply: acyclic_rank; exact: bd_edge_lt. Qed.

Lemma bd_observed : observed bdG = setT.
Proof. exact: setC0. Qed.

Lemma bd_paZ : pa bdG bZ = set0.
Proof. by apply/setP => w; rewrite in_pa in_set0; case: (bd_cases w) => ->. Qed.

Lemma bd_paY : pa bdG bY = [set bX; bZ].
Proof. by apply/setP => w; rewrite in_pa !inE; case: (bd_cases w) => ->. Qed.

Lemma bd_notZ : ~: [set bZ] = [set bX] :|: [set bY].
Proof. by apply/setP => w; rewrite !inE; case: (bd_cases w) => ->. Qed.

(* {Z} satisfies the back-door criterion relative to (X, Y) (Pearl09 Def. 3): X, Y, Z
   are distinct, Z is not a descendant of X, and the only back-door path, X ← Z → Y, is
   blocked at Z. The last condition is decided by the computable check. *)
Theorem bdG_backdoor : backdoor_criterion bdG [set bX] [set bY] [set bZ].
Proof.
split.
- by apply: disjoint3_set1; rewrite ?inE; vm_compute.
- by rewrite bd_observed subsetT.
- apply: de_set_disjoint => s x; rewrite !in_set1 => /eqP -> /eqP ->.
  by rewrite -ancb_ancestor; vm_compute.
- have H := backdoor_blockedP bdG [:: bX] [:: bY] [:: bZ].
  rewrite !set_seq1 in H.
  by apply/H; vm_compute.
Qed.

(* The empty set does not: X ← Z → Y is an unblocked back-door path. *)
Theorem bdG_empty_not_backdoor : ~ backdoor_criterion bdG [set bX] [set bY] set0.
Proof.
case=> _ _ _ H.
have bp : backdoor_path bdG bX bY [:: (false, bZ); (true, bY)] by vm_compute.
by have := H bX bY _ (set11 bX) (set11 bY) bp; rewrite blocks_pair in_set0.
Qed.

(* ---------------------------------------------------------------------------- *)
(* The formula.                                                                 *)

Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section BackDoorFormula.
Variable R : numFieldType.

Lemma prod_bd_notX (F : 'I_3 -> R) : \prod_(v | v \notin [set bX]) F v = F bZ * F bY.
Proof.
have -> : \prod_(v | v \notin [set bX]) F v = \prod_(v | v != bX) F v.
  by apply: eq_bigl => v; cbv beta; rewrite in_set1.
transitivity (F bZ * (F bY * \prod_(v | (v != bX) && (v != bZ) && (v != bY)) F v)).
  by rewrite (bigD1 bZ) // (bigD1 bY).
rewrite big_pred0 ?mulr1 // => v.
by case: (bd_cases v) => ->.
Qed.

Variable M : pcm R bdG.

(* The back-door formula, Pearl09 eq. (25), p. 115: "P(Y = y|do(X = x)) =
   ∑_s P(Y = y|X = x, S = s)P(S = s)", with S = {Z}, in every model on the back-door
   graph with a positive observed law (reading 51), for every number field R and all
   finite value sets. The values x and y are read off one assignment a; the sum runs
   over the values z of Z, and upd a bZ z is a with its value at Z replaced by z
   (reading 49). P(Y = y|X = x, S = s) is cond M [set bY] [set bX; bZ]. *)
Theorem backdoor_formula (a : assignment M) : positive_law M ->
  Pdo M [set bX] a [set bY] a =
  \sum_(z : value M bZ) cond M [set bY] [set bX; bZ] (upd a bZ z)
                       * prob M [set bZ] (upd a bZ z).
Proof.
move=> P.
rewrite (Pdo_truncated M [set bX] [set bY] a a bdG_acyclic).
transitivity (\sum_(b | agree (~: [set bZ]) b a) kernel M bZ b * kernel M bY b).
  apply: eq_big => [b | b _]; cbv beta.
    by rewrite bd_notZ agreeU andbC.
  exact: (prod_bd_notX (fun v => kernel M v b)).
rewrite (sum_agree1 bZ a); apply: eq_bigr => z _; cbv beta.
have nzY : prob M (pa bdG bY) (upd a bZ z) != 0.
  by apply: lt0r_neq0; apply: (positive_prob P); rewrite bd_observed subsetT.
rewrite (kernel_cond M bY (upd a bZ z) bdG_acyclic nzY) bd_paY mulrC.
congr (_ * _).
have := prob_parents_kernel M bZ (upd a bZ z) bdG_acyclic.
by rewrite bd_paZ setU0 prob_set0 mulr1 => ->.
Qed.

(* The same, for x and y given by two assignments: a is y with its value at X replaced
   by that of x. *)
Corollary backdoor_formula_xy (x y : assignment M) : positive_law M ->
  Pdo M [set bX] x [set bY] y =
  \sum_(z : value M bZ) cond M [set bY] [set bX; bZ] (upd (upd y bX (x bX)) bZ z)
                       * prob M [set bZ] (upd (upd y bX (x bX)) bZ z).
Proof.
move=> P.
transitivity (Pdo M [set bX] (upd y bX (x bX)) [set bY] (upd y bX (x bX))).
  apply: (Pdo_agree _ _ _ _ _ _ _ bdG_acyclic).
    by rewrite agree1 upd_eq eqxx.
  by rewrite agree1 upd_neq ?eqxx.
exact: (backdoor_formula _ P).
Qed.

End BackDoorFormula.
