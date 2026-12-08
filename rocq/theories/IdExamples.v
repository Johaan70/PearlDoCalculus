(* Phase V, unit V5, R6: the ID check on the graphs of SP08's figures, by vm_compute,
   each against the answer the paper states (with its page). The graphs are written in
   the corpus format of rocq/CORPUS.md, section 2: (n, edges, latent), each bidirected
   arc a ↔ b of a figure as a latent vertex with the two edges into a and b. Edge lists as
   transcribed in rocq/SOURCES.md, section R6.6. Every graph is accepted (its latent
   vertices have no parents), so each answer is Some b (reading 79). *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From PearlRocq Require Import MixedGraph IdAlgorithm.

Unset Printing Implicit Defensive.

Definition cgraph := (nat * seq (nat * nat) * seq nat)%type.

(* SP08 Fig. 1 (p. 1946), "Causal graphs where P(y|do(x)) is not identifiable".
   (a) X=0, Y=1: X → Y, X ↔ Y (the bow arc graph, p. 1949). *)
Definition fig1a : cgraph := (3, [:: (0, 1); (2, 0); (2, 1)], [:: 2]).
(* (b) X=0, Z=1, Y=2: X → Z, Z → Y, X ↔ Z. *)
Definition fig1b : cgraph := (4, [:: (0, 1); (1, 2); (3, 0); (3, 1)], [:: 3]).
(* (c) X=0, Z=1, Y=2: X → Y, X → Z, Z → Y, X ↔ Z. *)
Definition fig1c : cgraph := (4, [:: (0, 1); (0, 2); (1, 2); (3, 0); (3, 1)], [:: 3]).
(* (d) X=0, Z=1, Y=2: X → Y, Z → Y, X ↔ Z, Z ↔ Y. *)
Definition fig1d : cgraph :=
  (5, [:: (0, 2); (1, 2); (3, 0); (3, 1); (4, 1); (4, 2)], [:: 3; 4]).
(* (e) Z=0, X=1, Y=2: Z → X, X → Y, X ↔ Z, Z ↔ Y. *)
Definition fig1e : cgraph :=
  (5, [:: (0, 1); (1, 2); (3, 0); (3, 1); (4, 0); (4, 2)], [:: 3; 4]).
(* (f) X=0, Z=1, Y=2: X → Z, Z → Y, X ↔ Y, Z ↔ Y. *)
Definition fig1f : cgraph :=
  (5, [:: (0, 1); (1, 2); (3, 0); (3, 2); (4, 1); (4, 2)], [:: 3; 4]).
(* (g) X=0, Z1=1, Z2=2, Y=3: X → Z1, Z1 → Y, Z2 → Y, X ↔ Z2, Z1 ↔ Z2. *)
Definition fig1g : cgraph :=
  (6, [:: (0, 1); (1, 3); (2, 3); (4, 0); (4, 2); (5, 1); (5, 2)], [:: 4; 5]).
(* (h) Z=0, X=1, W=2, Y=3: Z → X, X → W, W → Y, Z ↔ X, Z ↔ W, Z ↔ Y, X ↔ Y. *)
Definition fig1h : cgraph :=
  (8, [:: (0, 1); (1, 2); (2, 3); (4, 0); (4, 1); (5, 0); (5, 2); (6, 0); (6, 3);
         (7, 1); (7, 3)], [:: 4; 5; 6; 7]).

(* SP08 Fig. 2 (p. 1948), "Causal graphs admitting identifiable effect P(y|do(x))".
   (a) X=0, Y=1: X → Y. *)
Definition fig2a : cgraph := (2, [:: (0, 1)], [::]).
(* (b) X=0, Z=1, Y=2: X → Y, X → Z, Z → Y, Z ↔ Y. *)
Definition fig2b : cgraph := (4, [:: (0, 1); (0, 2); (1, 2); (3, 1); (3, 2)], [:: 3]).
(* (c) Z=0, X=1, Y=2: Z → X, Z → Y, X → Y, Z ↔ Y. *)
Definition fig2c : cgraph := (4, [:: (0, 1); (0, 2); (1, 2); (3, 0); (3, 2)], [:: 3]).
(* (d) Z=0, X=1, Y=2: Z → X, Z → Y, X → Y, X ↔ Z. *)
Definition fig2d : cgraph := (4, [:: (0, 1); (0, 2); (1, 2); (3, 0); (3, 1)], [:: 3]).
(* (e) X=0, Z=1, Y=2: X → Z, Z → Y, X ↔ Y (the front-door graph, p. 1949; the graph
   of R5's FrontDoor.v and of rocq/CORPUS.md, section 7). *)
Definition fig2e : cgraph := (4, [:: (0, 1); (1, 2); (3, 0); (3, 2)], [:: 3]).
(* (f) X=0, Z1=1, Z2=2, Y=3: X → Z1, X → Y, Z1 → Y, Z1 → Z2, Z2 → Y, X ↔ Z2,
   Z1 ↔ Y. *)
Definition fig2f : cgraph :=
  (6, [:: (0, 1); (0, 3); (1, 2); (1, 3); (2, 3); (4, 0); (4, 2); (5, 1); (5, 3)],
   [:: 4; 5]).
(* (g) Z2=0, X=1, Z1=2, Z3=3, Y=4: Z2 → X, X → Z1, Z2 → Z1, Z2 → Z3, Z1 → Y, Z3 → Y,
   X ↔ Z2, X ↔ Z3, X ↔ Y, Z2 ↔ Y. *)
Definition fig2g : cgraph :=
  (9, [:: (0, 1); (0, 2); (0, 3); (1, 2); (2, 4); (3, 4); (5, 0); (5, 1); (6, 1);
         (6, 3); (7, 1); (7, 4); (8, 0); (8, 4)], [:: 5; 6; 7; 8]).

(* SP08 Fig. 3 (p. 1951). (a) W1=0, X=1, Y1=2, W2=3, Y2=4: W1 → X, X → Y1, W2 → Y2,
   W1 ↔ Y1, W1 ↔ W2, X ↔ W2, W1 ↔ Y2. (b) the same with W1 → W2. *)
Definition fig3a : cgraph :=
  (9, [:: (0, 1); (1, 2); (3, 4); (5, 0); (5, 2); (6, 0); (6, 3); (7, 1); (7, 3);
         (8, 0); (8, 4)], [:: 5; 6; 7; 8]).
Definition fig3b : cgraph :=
  (9, [:: (0, 1); (0, 3); (1, 2); (3, 4); (5, 0); (5, 2); (6, 0); (6, 3); (7, 1);
         (7, 3); (8, 0); (8, 4)], [:: 5; 6; 7; 8]).

(* SP08 Fig. 6 (p. 1954). (a) X=0, Z=1, Y=2: X → Z, Z → Y, X ↔ Z. (b) X=0, Z=1, Y=2:
   X → Z, Y → Z, X ↔ Z. *)
Definition fig6a : cgraph := (4, [:: (0, 1); (1, 2); (3, 0); (3, 1)], [:: 3]).
Definition fig6b : cgraph := (4, [:: (0, 1); (2, 1); (3, 0); (3, 1)], [:: 3]).

(* The back-door graph of R5 (BackDoor.v), Z=0, X=1, Y=2: Z → X, Z → Y, X → Y. *)
Definition bd_graph : cgraph := (3, [:: (0, 1); (0, 2); (1, 2)], [::]).

(* The bow: not identifiable (SP08 p. 1946, Fig. 1 (a); Theorem 10, p. 1949; its proof
   p. 1967; R4's bow_not_identifiable). This is the first ID case of rocq/CORPUS.md,
   section 7. *)
Theorem bow_id : id_case_check fig1a [:: 0] [:: 1] = Some false.
Proof. by vm_compute. Qed.

(* Fig. 1: P(y|do(x)) is not identifiable in any of the eight graphs (SP08 p. 1946,
   caption of Fig. 1). *)
Theorem fig1_id :
  [&& id_case_check fig1a [:: 0] [:: 1] == Some false,
      id_case_check fig1b [:: 0] [:: 2] == Some false,
      id_case_check fig1c [:: 0] [:: 2] == Some false,
      id_case_check fig1d [:: 0] [:: 2] == Some false,
      id_case_check fig1e [:: 1] [:: 2] == Some false,
      id_case_check fig1f [:: 0] [:: 2] == Some false,
      id_case_check fig1g [:: 0] [:: 3] == Some false
    & id_case_check fig1h [:: 1] [:: 3] == Some false].
Proof. by vm_compute. Qed.

(* The front-door graph: identifiable (SP08 p. 1948, caption of Fig. 2; p. 1949: "the
   effect of X on Y is identifiable"; R5b's frontdoor_identifiable). *)
Theorem frontdoor_id : id_case_check fig2e [:: 0] [:: 2] = Some true.
Proof. by vm_compute. Qed.

(* Fig. 2: P(y|do(x)) is identifiable in all seven graphs (SP08 p. 1948, caption of
   Fig. 2; p. 1949 for (f) and (g)). *)
Theorem fig2_id :
  [&& id_case_check fig2a [:: 0] [:: 1] == Some true,
      id_case_check fig2b [:: 0] [:: 2] == Some true,
      id_case_check fig2c [:: 1] [:: 2] == Some true,
      id_case_check fig2d [:: 1] [:: 2] == Some true,
      id_case_check fig2e [:: 0] [:: 2] == Some true,
      id_case_check fig2f [:: 0] [:: 3] == Some true
    & id_case_check fig2g [:: 1] [:: 4] == Some true].
Proof. by vm_compute. Qed.

(* The back-door graph: identifiable (Pearl09 p. 115, eq. (25); R5's backdoor_formula). *)
Theorem backdoor_id : id_case_check bd_graph [:: 1] [:: 2] = Some true.
Proof. by vm_compute. Qed.

(* Fig. 3 (a): P(y1, y2|do(x)) is identifiable (SP08 p. 1950: "we later prove that
   P(y1, y2|do(x)) in the graph in Fig. 3 (a) is identifiable"; the run of ID,
   pp. 1952-1953). *)
Theorem fig3a_id : id_case_check fig3a [:: 1] [:: 2; 4] = Some true.
Proof. by vm_compute. Qed.

(* Fig. 3 (b): it is not (SP08 p. 1951: "The graph in Fig. 3 (b) contains a hedge for
   P(y1, y2|do(x))"). *)
Theorem fig3b_id : id_case_check fig3b [:: 1] [:: 2; 4] = Some false.
Proof. by vm_compute. Qed.

(* Fig. 6: P(y|do(x)) is not identifiable in (a), identifiable in (b) (SP08 p. 1953;
   SP06 pp. 1-2). *)
Theorem fig6_id :
  (id_case_check fig6a [:: 0] [:: 2] == Some false)
  && (id_case_check fig6b [:: 0] [:: 2] == Some true).
Proof. by vm_compute. Qed.

(* The run of ID on Fig. 3 (a) (SP08 pp. 1952-1953). The mixed graph and its vertices. *)
Definition G3a : mgraph := projection fig3a.1.2 fig3a.2.
Definition V3a : seq nat := observed_of fig3a.1.1 fig3a.2.

(* The lines that fire, in the order of the recursion: line 3 (W = {W1}), line 4 on
   C(G \ {X, W1}), then for each c-component: {Y1}: line 2 (down to Fig. 5 (a)), line 7
   (down to Fig. 5 (b)), line 2, line 1; then the other c-components (reading 57). *)
Theorem fig3a_lines :
  ID_lines (fuel V3a) G3a V3a [:: 1] [:: 2; 4] = [:: 3; 4; 2; 7; 2; 1; 2; 1; 2; 6].
Proof. by vm_compute. Qed.

(* The first step: line 3 with W = {W1}, "we invoke line 3 and attempt to identify
   P_{x,w}(y_1, y_2)" (SP08 p. 1952). *)
Theorem fig3a_line3 :
  id_step G3a V3a [:: 1] [:: 2; 4] = (3, Calls [:: (V3a, [:: 1; 0], [:: 2; 4])]).
Proof. by vm_compute. Qed.

(* On G_{W1, X, Y1} (Fig. 5 (a): W1 → X, X → Y1, W1 ↔ Y1), identifying P_{x,w}(y1):
   line 7, with S′ = {W1, Y1} and the intervention set reduced to {W1}, "reducing the
   problem to computing P_w(y_1)" on Fig. 5 (b) (SP08 p. 1953). *)
Theorem fig5a_line7 :
  id_step G3a [:: 0; 1; 2] [:: 0; 1] [:: 2] = (7, Calls [:: ([:: 0; 2], [:: 0], [:: 2])]).
Proof. by vm_compute. Qed.
