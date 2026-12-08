(* Phase V, unit V5, V4 response 5: the test of line 5 of ID, [size (C G V) <= 1] in
   IdAlgorithm.v's [id_step], against SP08 Fig. 4, line 5, "if C(G) = {G}, throw
   FAIL(G, G ∩ S)" (p. 1952). C(G_V) is empty only when V is ([C_nonempty]), and when it
   has one element, that element has exactly the vertices of V ([C_single]): so on a
   nonempty V the test says "C(G) = {G}". On an empty V it also fires ([line5_empty]);
   reading 56 says why ID's recursion never reaches an empty V on valid input.
   Sources: rocq/SOURCES.md, sections R6.2 and R6.4; reading 56 in rocq/DEFINITIONS.md. *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From PearlRocq Require Import MixedGraph IdAlgorithm.

Unset Printing Implicit Defensive.

Section Line5.
Implicit Types (G : mgraph) (V X Y S : seq nat).

(* Every vertex lies in its own district (RERS Suppl. p. 2: "The district of a is the set
   of vertices that are connected to a by a bidirected path (including a itself)"). *)
Lemma district_self G V v : v \in V -> v \in district G V v.
Proof. by move=> vV; rewrite /district; apply/mem_closure1; split=> //; exists [::]. Qed.

(* C(G_V) has an element as soon as V has a vertex (SP06 p. 3: G is "uniquely
   partitioned into a set C(G) of maximal C-components"). *)
Theorem C_nonempty G V v : v \in V -> C G V != [::].
Proof.
move=> vV; have H : district G V v \in C G V by apply/CP; exists v.
by apply/eqP => E; rewrite E in_nil in H.
Qed.

(* "C(G) = {G}": if C(G_V) has a single element S, then S has exactly the vertices of V
   (SP08 p. 1952: "If the entire graph is a single C-component already"). *)
Theorem C_single G V S : C G V = [:: S] -> forall v, (v \in S) = (v \in V).
Proof.
move=> E v; have SC : S \in C G V by rewrite E mem_head.
apply/idP/idP => [vS | vV]; first exact: (C_in SC v vS).
have H : district G V v \in C G V by apply/CP; exists v.
move: H; rewrite E mem_seq1 => /eqP <-.
exact: district_self.
Qed.

(* So on a nonempty V the test of line 5 is "C(G_V) has exactly one element". *)
Theorem line5_test G V v : v \in V -> (size (C G V) <= 1) = (size (C G V) == 1).
Proof.
move=> vV; have /eqP N := @C_nonempty G V v vV.
by case: (C G V) N => [|S [|T Ts]] N.
Qed.

(* On an empty V with X nonempty (input outside reading 31: X is not a subset of V),
   lines 1-4 do not apply and line 5 fires, since C(G_∅) is empty. With the test
   [size (C G V) == 1] the step would go on to line 7 with S′ = ∅ and call ID on the same
   empty V, a call that does not decrease the measure [mu] (reading 56). *)
Theorem line5_empty G x X Y : id_step G [::] (x :: X) Y = (5, Fails).
Proof. reflexivity. Qed.

End Line5.
