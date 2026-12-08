(* Phase V, unit V5, V4 response 6: the examples of readings 26, 33 and 57 (the ID
   algorithm, SP08 Fig. 4, and its run on Fig. 3 (a)), by vm_compute: where the
   alternatives of each reading give different results, or why they cannot.
   Sources: rocq/SOURCES.md, sections R6.4 and R6.6; readings 26, 33 and 57 in
   rocq/DEFINITIONS.md. *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From PearlRocq Require Import MixedGraph IdAlgorithm IdExamples.

Unset Printing Implicit Defensive.

(* ---------------------------------------------------------------------------- *)
(* Reading 26: line 4 for k >= 2 only.                                          *)

(* The bow, SP08 Fig. 1 (a) (X = 0, Y = 1): its mixed graph and observed vertices. *)
Definition G1a : mgraph := projection fig1a.1.2 fig1a.2.
Definition V1a : seq nat := observed_of fig1a.1.1 fig1a.2.

(* At the first step C(G \ {X}) = {{Y}}: k = 1. ID, as read (line 4 for k >= 2), fails
   at once, at line 5. Read literally (line 4 for every k >= 1), line 4 would make the
   single call ID(y, v \ {y}, P, G) on (V, V \ {Y}, {Y}), which is the input itself, and
   the recursion would not end. *)
Theorem bow_k1 :
  [&& ID_lines (fuel V1a) G1a V1a [:: 0] [:: 1] == [:: 5],
      C G1a (diff V1a [:: 0]) == [:: [:: 1]]
    & [seq (V1a, diff V1a s, s) | s <- C G1a (diff V1a [:: 0])]
        == [:: (V1a, [:: 0], [:: 1])]].
Proof. by vm_compute. Qed.

(* ---------------------------------------------------------------------------- *)
(* Reading 33: "C(G \ {X}) = {G}" on Fig. 3 (a) (W1 = 0, X = 1, Y1 = 2, W2 = 3,      *)
(* Y2 = 4).                                                                      *)

(* Both corrections of the sentence hold on the figure: C(G \ {X}) is the single set
   {W1, Y1, W2, Y2}, and C(G) the single set of all five vertices. *)
Theorem fig3a_C :
  (C G3a (diff V3a [:: 1]) == [:: [:: 0; 2; 3; 4]]) && (C G3a V3a == [:: V3a]).
Proof. by vm_compute. Qed.

(* ---------------------------------------------------------------------------- *)
(* Reading 57: Fig. 3 (a) with an arc W2 ↔ Y2 added (the latent vertex 9).       *)

Definition fig3a_arc : IdExamples.cgraph :=
  (10, fig3a.1.2 ++ [:: (9, 3); (9, 4)], [:: 5; 6; 7; 8; 9]).
Definition G3a_arc : mgraph := projection fig3a_arc.1.2 fig3a_arc.2.

(* The observed vertices are those of Fig. 3 (a). *)
Lemma fig3a_arc_V : observed_of fig3a_arc.1.1 fig3a_arc.2 = V3a.
Proof. by vm_compute. Qed.

(* With the arc, C(G \ {X, W1}) = {{Y1}, {W2, Y2}}, the grouping of the walk-through
   (SP08 p. 1952), and the run is the paper's: line 3, line 4, then for {Y1} lines 2, 7,
   2, 1 and for {W2, Y2} lines 2, 1. The answer is still "identifiable". *)
Theorem fig3a_arc_lines :
  [&& C G3a_arc (diff V3a [:: 1; 0]) == [:: [:: 2]; [:: 3; 4]],
      ID_lines (fuel V3a) G3a_arc V3a [:: 1] [:: 2; 4] == [:: 3; 4; 2; 7; 2; 1; 2; 1]
    & id_case_check fig3a_arc [:: 1] [:: 2; 4] == Some true].
Proof. by vm_compute. Qed.

(* Without the arc (the figure as drawn), C(G \ {X, W1}) has three elements
   (fig3a_lines in IdExamples.v gives the run). *)
Theorem fig3a_C_XW1 : C G3a (diff V3a [:: 1; 0]) == [:: [:: 2]; [:: 3]; [:: 4]].
Proof. by vm_compute. Qed.
