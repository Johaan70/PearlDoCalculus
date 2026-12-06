(* Phase V, unit V5, R5b: the effect of X on Y in the front-door graph (SP08 Fig. 2 (e))
   is identifiable in R4's sense (Pearl09 Def. 2), as a consequence of the front-door
   formula of R5: SP08 p. 1949, "Whenever these three conditions hold, the effect of X on
   Y is identifiable".
   Sources: rocq/SOURCES.md, sections R4.1 and R5.5; readings in rocq/DEFINITIONS.md
   (47, 49, 51, 52). *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq path choice.
From mathcomp Require Import fintype fingraph finfun finset bigop ssralg ssrnum.
From PearlRocq Require Import Graph DepFun Model Identifiable Adjustment FrontDoor.
From PearlRocq Require Import Transport.

Unset Printing Implicit Defensive.

Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Lemma fd_X_in : fX \in observed fdG.
Proof. by rewrite fd_observed !inE. Qed.

Lemma fd_Z_in : fZ \in observed fdG.
Proof. by rewrite fd_observed !inE. Qed.

Lemma fd_YZX_sub : [set fY] :|: [set fZ; fX] \subset observed fdG.
Proof. by rewrite fd_YZX_obs; exact: subxx. Qed.

Section FrontDoorIdentifiable.
Variable R : numFieldType.

(* P_x(y) with x and y read off one assignment: y with its value at X replaced by that
   of x (reading 49). *)
Lemma fd_Pdo_upd (M : pcm R fdG) (x y : assignment M) :
  Pdo M [set fX] x [set fY] y
    = Pdo M [set fX] (upd y fX (x fX)) [set fY] (upd y fX (x fX)).
Proof.
apply: (Pdo_agree _ _ _ _ _ _ _ fdG_acyclic).
  by rewrite agree1 upd_eq eqxx.
by rewrite agree1 upd_neq ?eqxx.
Qed.

(* Two models on the front-door graph with positive observed laws that agree at
   corresponding assignments have the same P_x(y) at corresponding assignments: each
   term of the front-door formula, P(z | x), P(y | z, x') and P(x'), is a marginal or a
   conditional of the observed law ([prob_corresp], [cond_corresp]), and the sums over
   the values of Z and of X are carried along the identification E ([sum_vcast]). *)
Lemma fd_identifiable_at (M1 M2 : pcm R fdG) (E : same_observed_values M1 M2)
    (a1 : assignment M1) (a2 : assignment M2) :
  positive_law M1 -> positive_law M2 -> same_observed_law E -> corresp E a1 a2 ->
  Pdo M1 [set fX] a1 [set fY] a1 = Pdo M2 [set fX] a2 [set fY] a2.
Proof.
move=> P1 P2 HP Ha.
rewrite (frontdoor_formula R M1 a1 P1) (frontdoor_formula R M2 a2 P2).
apply: (sum_vcast (E fZ fd_Z_in)) => z; cbv beta.
have Hz := corresp_upd fZ fd_Z_in z Ha.
congr (_ * _); first exact: (cond_corresp _ _ _ _ HP fd_ZX_obs fd_X_obs Hz).
apply: (sum_vcast (E fX fd_X_in)) => t; cbv beta.
have Ht := corresp_upd fX fd_X_in t Hz.
congr (_ * _); first exact: (cond_corresp _ _ _ _ HP fd_YZX_sub fd_ZX_obs Ht).
exact: (prob_corresp _ _ _ HP fd_X_obs Ht).
Qed.

(* The front-door effect is identifiable: Pearl09 Def. 2, p. 109 (R4's `Identifiable`),
   for X = {X} and Y = {Y} in the front-door graph, for every number field R. SP08
   p. 1949: "Whenever these three conditions hold, the effect of X on Y is identifiable"
   (the three conditions hold in this graph: `fdG_frontdoor`); Pearl09 p. 109: "Q depends
   on P only, and should therefore be expressible in terms of the parameters of P"; here
   the converse, from the expression (the front-door formula, `frontdoor_formula`) to
   identifiability (reading 52). *)
Theorem frontdoor_identifiable : Identifiable R fdG [set fX] [set fY].
Proof.
move=> _ _ _ _ M1 M2 E P1 P2 HP x1 y1 x2 y2 Hx Hy.
rewrite (fd_Pdo_upd M1 x1 y1) (fd_Pdo_upd M2 x2 y2).
apply: (fd_identifiable_at _ _ E _ _ P1 P2 HP).
rewrite -(Hx fX fd_X_in).
exact: (corresp_upd fX fd_X_in (x1 fX) Hy).
Qed.

End FrontDoorIdentifiable.
