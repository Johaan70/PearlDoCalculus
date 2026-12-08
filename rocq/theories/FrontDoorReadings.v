(* Phase V, unit V5, V4 response 4: the examples of reading 22 (the front-door criterion),
   by vm_compute. (1) On SP08's own Fig. 2 (e) there is a back-door path from X to Z, so
   SP08's second condition, "there are no back-door paths from X to Z" (p. 1949), read
   literally, fails there, while the reading taken (no such path is unblocked given the
   empty set) holds ([fdG_frontdoor]). (2) A graph with two treatments, X1 and X2, in
   which {Z} satisfies [frontdoor_criterion] (reading (b): Z intercepts every directed
   path) but not SP08's first condition read literally (reading (a): Z blocks every
   front-door path), and in which ID identifies the effect.
   Sources: rocq/SOURCES.md, sections R5.1, R5.5, R6.6; reading 22 in
   rocq/DEFINITIONS.md. *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From mathcomp Require Import fintype finset.
From PearlRocq Require Import Graph DSep DSepCheck Model Criteria FrontDoor.
From PearlRocq Require Import CorpusGraph MixedGraph IdAlgorithm CorpusCheck.

Unset Printing Implicit Defensive.

(* A set of two vertices given by a sequence (a helper, as Criteria.v's [set_seq1]). *)
Lemma set_seq2 {n} (a b : 'I_n) : [set x in [:: a; b]] = [set a; b].
Proof. by apply/setP => v; rewrite !inE. Qed.

(* ---------------------------------------------------------------------------- *)
(* (1) SP08 Fig. 2 (e) (FrontDoor.v: U = 0 latent, X = 1, Z = 2, Y = 3).        *)

(* The path X ← U → Y ← Z, the arc X ↔ Y followed by the edge Z → Y, is a back-door path
   from X to Z (SP08 p. 1947: "A path connecting X and Y which begins with an arrow
   pointing to X is called a back-door path from X"; reading 20). So "there are no
   back-door paths from X to Z" (SP08 p. 1949), read literally, fails on the graph of
   which SP08 says "The front-door criterion holds in the graph shown in Fig. 2 (e)". The
   path has the collider Y, so the empty set blocks it (reading 22). *)
Theorem fdG_literal_backdoor :
  backdoor_path fdG fX fZ [:: (false, fU); (true, fY); (false, fZ)].
Proof. by vm_compute. Qed.

(* ---------------------------------------------------------------------------- *)
(* (2) Two treatments: Fig. 2 (e) with a second treatment X2 → Z.                *)

(* The vertices: U = 0 (latent), X1 = 1, X2 = 2, Z = 3, Y = 4; the edges U → X1, U → Y
   (the arc X1 ↔ Y), X1 → Z, X2 → Z, Z → Y. A graph of our own (reading 22). *)
Definition fd2_edges : seq (nat * nat) := [:: (0, 1); (0, 4); (1, 3); (2, 3); (3, 4)].
Definition fd2_latent : seq nat := [:: 0].
Definition fd2G : graph 5 := cgraph 5 fd2_edges fd2_latent.

Definition tU : 'I_5 := @Ordinal 5 0 isT.
Definition tX1 : 'I_5 := @Ordinal 5 1 isT.
Definition tX2 : 'I_5 := @Ordinal 5 2 isT.
Definition tZ : 'I_5 := @Ordinal 5 3 isT.
Definition tY : 'I_5 := @Ordinal 5 4 isT.

(* It is a well-formed corpus graph: acyclic, and its latent vertex has no parent. *)
Lemma fd2_ok : graph_ok 5 fd2_edges fd2_latent.
Proof. by vm_compute. Qed.

Theorem fd2G_acyclic : acyclic fd2G.
Proof. exact: (@graph_ok_acyclic 5 fd2_edges fd2_latent fd2_ok). Qed.

Theorem fd2G_latent_exogenous : latent_exogenous fd2G.
Proof.
have [H _] := @graph_ok_accepted 5 fd2_edges fd2_latent [::] [::] fd2_ok.
exact: H.
Qed.

(* {Z} satisfies the front-door criterion relative to ({X1, X2}, {Y}), as read in reading
   22: the sets are pairwise disjoint, Z is observed, every directed path from X1 or X2 to
   Y passes through Z, no back-door path from X1 or X2 to Z is unblocked given the empty
   set, and {X1, X2} blocks every back-door path from Z to Y. *)
Theorem fd2_frontdoor : frontdoor_criterion fd2G [set tX1; tX2] [set tY] [set tZ].
Proof.
split.
- by rewrite -set_seq2 -!set_seq1 disjoint3_seqE; vm_compute.
- by rewrite sub1set /observed in_setC /fd2G cgraph_latent; vm_compute.
- have H := interceptP fd2G [:: tX1; tX2] [:: tY] [:: tZ].
  rewrite set_seq2 !set_seq1 in H.
  by apply/H; vm_compute.
- have H := backdoor_blockedP fd2G [:: tX1; tX2] [:: tZ] [::].
  rewrite set_seq2 set_seq1 set_seq0 in H.
  by apply/H; vm_compute.
- have H := backdoor_blockedP fd2G [:: tZ] [:: tY] [:: tX1; tX2].
  rewrite set_seq2 !set_seq1 in H.
  by apply/H; vm_compute.
Qed.

(* SP08's first condition read literally fails: the front-door path
   X2 → Z ← X1 ← U → Y is not blocked by {Z} (its collider Z is in {Z}; X1 and U are
   non-colliders outside it). *)
Theorem fd2_not_frontdoor_paths : ~ frontdoor_blocked fd2G [set tX1; tX2] [set tY] [set tZ].
Proof.
have H := frontdoor_blockedP fd2G [:: tX1; tX2] [:: tY] [:: tZ].
rewrite set_seq2 !set_seq1 in H.
by move=> /H; vm_compute.
Qed.

(* ID identifies P(y | do(x1, x2)) in it (SP08 Fig. 4, R6's check). *)
Theorem fd2_id : id_case_check (5, fd2_edges, fd2_latent) [:: 1; 2] [:: 4] = Some true.
Proof. by vm_compute. Qed.
