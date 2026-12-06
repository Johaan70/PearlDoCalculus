(* Phase V, unit V5, R7: a sample corpus in the file format of rocq/CORPUS.md, section 6
   (format version 2), checked by vm_compute. Its cases come from the papers: the
   examples of Pearl09 pp. 106 and 114 and SP08's figures, each with the answer the paper
   states or that its definition gives. Two negative controls (one d-separation case,
   one ID case) carry a deliberately wrong expected answer. Theorems: the failures are
   exactly the two controls and the sample passes ([sample_failures], [sample_ok]); one
   more wrong answer makes it fail ([sample_flipped_not_ok]); malformed cases are reported
   as malformed and never pass ([malformed_dsep_failures], [malformed_id_failures],
   [malformed_not_ok]); formula cases are malformed until unit R8, and a wrong version or
   wrong counts are reported ([header_failures]). *)
From PearlRocq Require Import CorpusFormat CorpusCheck.

Unset Printing Implicit Defensive.

Module Sample.

Definition corpus_version : nat := 2.
Definition corpus_counts : nat * nat * nat := (27, 22, 0).
Definition corpus_controls : seq (nat * nat) := [:: (0, 4); (1, 12)].

(* The d-separation cases. *)
Definition dsep_chunk_0 : seq dsep_case := [::
  (* Pearl09 p. 106, the model Z → X → Y with its error terms: Z=0, X=1, Y=2, U_Z=3,
     U_X=4, U_Y=5. "the path U_Z → Z → X → Y is blocked by S = {Z} and by S = {X}". *)
  (0, (6, [:: (0, 1); (1, 2); (3, 0); (4, 1); (5, 2)], [:: 3; 4; 5]), [:: 3], [:: 2], [:: 0], true);
  (1, (6, [:: (0, 1); (1, 2); (3, 0); (4, 1); (5, 2)], [:: 3; 4; 5]), [:: 3], [:: 2], [:: 1], true);
  (2, (6, [:: (0, 1); (1, 2); (3, 0); (4, 1); (5, 2)], [:: 3; 4; 5]), [:: 3], [:: 2], [::], false);
  (* "the path U_Z → Z → X ← U_X is blocked by the null set {∅} but is not blocked by
     S = {Y}, since Y is a descendant of the collider X". Case 4 is a negative control:
     the right answer is false. *)
  (3, (6, [:: (0, 1); (1, 2); (3, 0); (4, 1); (5, 2)], [:: 3; 4; 5]), [:: 3], [:: 4], [::], true);
  (4, (6, [:: (0, 1); (1, 2); (3, 0); (4, 1); (5, 2)], [:: 3; 4; 5]), [:: 3], [:: 4], [:: 2], true);
  (5, (6, [:: (0, 1); (1, 2); (3, 0); (4, 1); (5, 2)], [:: 3; 4; 5]), [:: 3], [:: 4], [:: 1], false);
  (* A chain 0 → 1 → 2, a fork 0 ← 1 → 2, a collider 0 → 1 ← 2 (Pearl09 p. 106). *)
  (6, (3, [:: (0, 1); (1, 2)], [::]), [:: 0], [:: 2], [::], false);
  (7, (3, [:: (0, 1); (1, 2)], [::]), [:: 0], [:: 2], [:: 1], true);
  (8, (3, [:: (1, 0); (1, 2)], [::]), [:: 0], [:: 2], [::], false);
  (9, (3, [:: (1, 0); (1, 2)], [::]), [:: 0], [:: 2], [:: 1], true);
  (10, (3, [:: (0, 1); (2, 1)], [::]), [:: 0], [:: 2], [::], true);
  (11, (3, [:: (0, 1); (2, 1)], [::]), [:: 0], [:: 2], [:: 1], false);
  (* The collider with a child 1 → 3: conditioning on the descendant opens it. *)
  (12, (4, [:: (0, 1); (1, 3); (2, 1)], [::]), [:: 0], [:: 2], [:: 3], false);
  (13, (4, [:: (0, 1); (1, 3); (2, 1)], [::]), [:: 0], [:: 2], [::], true);
  (* Pearl09 Fig. 4 (p. 114) without the arrow X → W_3, so that d-separation of X and Y
     is the blocking of the back-door paths: Z_1=0, Z_2=1, Z_3=2, W_1=3, W_2=4, X=5,
     W_3=6, Y=7. "the sets {Z_1, Z_2, Z_3}, {Z_1, Z_3}, {W_1, Z_3}, and {W_2, Z_3}, each
     is sufficient for adjustment"; "{Z_2, Z_3}" (p. 115); "The set {Z_3}, however, is
     not sufficient". *)
  (14, (8, [:: (0, 2); (0, 3); (1, 2); (1, 4); (2, 5); (2, 7); (3, 5); (4, 7); (6, 7)], [::]),
   [:: 5], [:: 7], [:: 0; 1; 2], true);
  (15, (8, [:: (0, 2); (0, 3); (1, 2); (1, 4); (2, 5); (2, 7); (3, 5); (4, 7); (6, 7)], [::]),
   [:: 5], [:: 7], [:: 0; 2], true);
  (16, (8, [:: (0, 2); (0, 3); (1, 2); (1, 4); (2, 5); (2, 7); (3, 5); (4, 7); (6, 7)], [::]),
   [:: 5], [:: 7], [:: 2; 3], true);
  (17, (8, [:: (0, 2); (0, 3); (1, 2); (1, 4); (2, 5); (2, 7); (3, 5); (4, 7); (6, 7)], [::]),
   [:: 5], [:: 7], [:: 2; 4], true);
  (18, (8, [:: (0, 2); (0, 3); (1, 2); (1, 4); (2, 5); (2, 7); (3, 5); (4, 7); (6, 7)], [::]),
   [:: 5], [:: 7], [:: 1; 2], true);
  (19, (8, [:: (0, 2); (0, 3); (1, 2); (1, 4); (2, 5); (2, 7); (3, 5); (4, 7); (6, 7)], [::]),
   [:: 5], [:: 7], [:: 2], false);
  (20, (8, [:: (0, 2); (0, 3); (1, 2); (1, 4); (2, 5); (2, 7); (3, 5); (4, 7); (6, 7)], [::]),
   [:: 5], [:: 7], [::], false);
  (* SP08 Fig. 6 (b) (p. 1954): X=0, Z=1, Y=2, X → Z ← Y, X ↔ Z (latent 3). *)
  (21, (4, [:: (0, 1); (2, 1); (3, 0); (3, 1)], [:: 3]), [:: 0], [:: 2], [::], true);
  (22, (4, [:: (0, 1); (2, 1); (3, 0); (3, 1)], [:: 3]), [:: 0], [:: 2], [:: 1], false);
  (* The bow arc graph (SP08 Fig. 1 (a); rocq/CORPUS.md, section 7). *)
  (23, (3, [:: (0, 1); (2, 0); (2, 1)], [:: 2]), [:: 0], [:: 1], [::], false);
  (* With X or Y empty the answer is true (CORPUS.md, section 3). *)
  (24, (3, [:: (0, 1); (2, 0); (2, 1)], [:: 2]), [::], [:: 1], [::], true);
  (25, (3, [:: (0, 1); (2, 0); (2, 1)], [:: 2]), [:: 0], [::], [::], true);
  (* Pearl09 p. 106 again, sets: {U_Z, U_X} and {Y} given {X}. *)
  (26, (6, [:: (0, 1); (1, 2); (3, 0); (4, 1); (5, 2)], [:: 3; 4; 5]), [:: 3; 4], [:: 2], [:: 1],
   true)
].

Definition dsep_cases : seq dsep_case := dsep_chunk_0.

(* The ID cases: SP08 Fig. 1 (p. 1946, not identifiable), Fig. 2 (p. 1948,
   identifiable), Fig. 3 (p. 1951), Fig. 6 (p. 1954), Pearl09 Fig. 4 (p. 114, all
   observed), the bow with X empty (line 1), and the back-door graph Z → X → Y, Z → Y.
   Case 12 (the front-door graph, Fig. 2 (e)) is a negative control: the right answer
   is true. *)
Definition id_chunk_0 : seq id_case := [::
  (0, (3, [:: (0, 1); (2, 0); (2, 1)], [:: 2]), [:: 0], [:: 1], false);
  (1, (4, [:: (0, 1); (1, 2); (3, 0); (3, 1)], [:: 3]), [:: 0], [:: 2], false);
  (2, (4, [:: (0, 1); (0, 2); (1, 2); (3, 0); (3, 1)], [:: 3]), [:: 0], [:: 2], false);
  (3, (5, [:: (0, 2); (1, 2); (3, 0); (3, 1); (4, 1); (4, 2)], [:: 3; 4]), [:: 0], [:: 2], false);
  (4, (5, [:: (0, 1); (1, 2); (3, 0); (3, 1); (4, 0); (4, 2)], [:: 3; 4]), [:: 1], [:: 2], false);
  (5, (5, [:: (0, 1); (1, 2); (3, 0); (3, 2); (4, 1); (4, 2)], [:: 3; 4]), [:: 0], [:: 2], false);
  (6, (6, [:: (0, 1); (1, 3); (2, 3); (4, 0); (4, 2); (5, 1); (5, 2)], [:: 4; 5]), [:: 0], [:: 3],
   false);
  (7, (8, [:: (0, 1); (1, 2); (2, 3); (4, 0); (4, 1); (5, 0); (5, 2); (6, 0); (6, 3); (7, 1);
             (7, 3)], [:: 4; 5; 6; 7]), [:: 1], [:: 3], false);
  (8, (2, [:: (0, 1)], [::]), [:: 0], [:: 1], true);
  (9, (4, [:: (0, 1); (0, 2); (1, 2); (3, 1); (3, 2)], [:: 3]), [:: 0], [:: 2], true);
  (10, (4, [:: (0, 1); (0, 2); (1, 2); (3, 0); (3, 2)], [:: 3]), [:: 1], [:: 2], true);
  (11, (4, [:: (0, 1); (0, 2); (1, 2); (3, 0); (3, 1)], [:: 3]), [:: 1], [:: 2], true);
  (12, (4, [:: (0, 1); (1, 2); (3, 0); (3, 2)], [:: 3]), [:: 0], [:: 2], false);
  (13, (6, [:: (0, 1); (0, 3); (1, 2); (1, 3); (2, 3); (4, 0); (4, 2); (5, 1); (5, 3)],
        [:: 4; 5]), [:: 0], [:: 3], true);
  (14, (9, [:: (0, 1); (0, 2); (0, 3); (1, 2); (2, 4); (3, 4); (5, 0); (5, 1); (6, 1); (6, 3);
              (7, 1); (7, 4); (8, 0); (8, 4)], [:: 5; 6; 7; 8]), [:: 1], [:: 4], true);
  (15, (9, [:: (0, 1); (1, 2); (3, 4); (5, 0); (5, 2); (6, 0); (6, 3); (7, 1); (7, 3); (8, 0);
              (8, 4)], [:: 5; 6; 7; 8]), [:: 1], [:: 2; 4], true);
  (16, (9, [:: (0, 1); (0, 3); (1, 2); (3, 4); (5, 0); (5, 2); (6, 0); (6, 3); (7, 1); (7, 3);
              (8, 0); (8, 4)], [:: 5; 6; 7; 8]), [:: 1], [:: 2; 4], false);
  (17, (4, [:: (0, 1); (1, 2); (3, 0); (3, 1)], [:: 3]), [:: 0], [:: 2], false);
  (18, (4, [:: (0, 1); (2, 1); (3, 0); (3, 1)], [:: 3]), [:: 0], [:: 2], true);
  (19, (8, [:: (0, 2); (0, 3); (1, 2); (1, 4); (2, 5); (2, 7); (3, 5); (4, 7); (5, 6); (6, 7)],
        [::]), [:: 5], [:: 7], true);
  (20, (3, [:: (0, 1); (2, 0); (2, 1)], [:: 2]), [::], [:: 1], true);
  (21, (3, [:: (0, 1); (0, 2); (1, 2)], [::]), [:: 1], [:: 2], true)
].

Definition id_cases : seq id_case := id_chunk_0.

Definition formula_cases : seq formula_case := [::].

End Sample.

(* The sample: the failures are exactly the two controls, and it passes. *)
Theorem sample_failures :
  corpus_failures Sample.corpus_version Sample.corpus_counts Sample.corpus_controls
    Sample.dsep_cases Sample.id_cases Sample.formula_cases
  = [:: (0, 4, 0, true, false); (1, 12, 0, false, true)].
Proof. vm_compute. reflexivity. Qed.

Theorem sample_ok :
  corpus_ok Sample.corpus_version Sample.corpus_counts Sample.corpus_controls
    Sample.dsep_cases Sample.id_cases Sample.formula_cases = true.
Proof. vm_compute. reflexivity. Qed.

(* One more wrong answer (case 7 of the d-separation list) makes the sample fail. *)
Definition flip_dsep (c : dsep_case) : dsep_case := (c.1, ~~ c.2).

Definition flipped_dsep : seq dsep_case :=
  [seq if dsep_id c == 7 then flip_dsep c else c | c <- Sample.dsep_cases].

Theorem sample_flipped_not_ok :
  corpus_failures Sample.corpus_version Sample.corpus_counts Sample.corpus_controls
    flipped_dsep Sample.id_cases Sample.formula_cases
  = [:: (0, 4, 0, true, false); (0, 7, 0, false, true); (1, 12, 0, false, true)]
  /\ corpus_ok Sample.corpus_version Sample.corpus_counts Sample.corpus_controls
       flipped_dsep Sample.id_cases Sample.formula_cases = false.
Proof. split; vm_compute; reflexivity. Qed.

(* Malformed d-separation cases, one per condition of CORPUS.md, sections 1-3: a
   directed cycle; a wrong number; unsorted edges; X and Y not disjoint; an unsorted X;
   a vertex not below n; a loop; a latent vertex with a parent; 13 vertices; no vertex;
   X and Z not disjoint; a repeated edge. *)
Definition malformed_dsep : seq dsep_case := [::
  (0, (2, [:: (0, 1); (1, 0)], [::]), [:: 0], [:: 1], [::], true);
  (5, (2, [:: (0, 1)], [::]), [:: 0], [:: 1], [::], false);
  (2, (3, [:: (1, 2); (0, 1)], [::]), [:: 0], [:: 2], [::], false);
  (3, (2, [:: (0, 1)], [::]), [:: 0], [:: 0], [::], false);
  (4, (3, [:: (0, 1)], [::]), [:: 1; 0], [:: 2], [::], true);
  (5, (2, [:: (0, 1)], [::]), [:: 0], [:: 2], [::], true);
  (6, (2, [:: (0, 0); (0, 1)], [::]), [:: 0], [:: 1], [::], false);
  (7, (3, [:: (0, 1); (1, 2)], [:: 1]), [:: 0], [:: 2], [::], false);
  (8, (13, [:: (0, 1)], [::]), [:: 0], [:: 1], [::], false);
  (9, (0, [::], [::]), [::], [::], [::], true);
  (10, (3, [:: (0, 1); (1, 2)], [::]), [:: 0], [:: 2], [:: 0], true);
  (11, (2, [:: (0, 1); (0, 1)], [::]), [:: 0], [:: 1], [::], false)
].

Theorem malformed_dsep_failures :
  corpus_failures 2 (12, 0, 0) [::] malformed_dsep [::] [::]
  = [:: (0, 0, 1, true, false); (0, 1, 1, false, false); (0, 2, 1, false, false);
        (0, 3, 1, false, false); (0, 4, 1, true, false); (0, 5, 1, true, false);
        (0, 6, 1, false, false); (0, 7, 1, false, false); (0, 8, 1, false, false);
        (0, 9, 1, true, false); (0, 10, 1, true, false); (0, 11, 1, false, false)].
Proof. vm_compute. reflexivity. Qed.

(* Malformed ID cases (CORPUS.md, section 4): X latent; Y empty; X and Y not disjoint;
   a latent vertex with a parent; Y latent. *)
Definition malformed_id : seq id_case := [::
  (0, (3, [:: (0, 1); (2, 0); (2, 1)], [:: 2]), [:: 2], [:: 1], true);
  (1, (2, [:: (0, 1)], [::]), [:: 0], [::], true);
  (2, (2, [:: (0, 1)], [::]), [:: 1], [:: 1], true);
  (3, (3, [:: (0, 1); (0, 2)], [:: 2]), [:: 0], [:: 1], true);
  (4, (3, [:: (0, 1); (2, 0); (2, 1)], [:: 2]), [:: 0], [:: 2], false)
].

Theorem malformed_id_failures :
  corpus_failures 2 (0, 5, 0) [::] [::] malformed_id [::]
  = [:: (1, 0, 1, true, false); (1, 1, 1, true, false); (1, 2, 1, true, false);
        (1, 3, 1, true, false); (1, 4, 1, false, false)].
Proof. vm_compute. reflexivity. Qed.

(* A malformed case never passes, even when listed as a control. *)
Theorem malformed_not_ok :
  corpus_ok 2 (12, 0, 0) [seq (0, i) | i <- iota 0 12] malformed_dsep [::] [::] = false
  /\ corpus_ok 2 (0, 5, 0) [seq (1, i) | i <- iota 0 5] [::] malformed_id [::] = false.
Proof. split; vm_compute; reflexivity. Qed.

(* The front-door formula case of CORPUS.md, section 7, with its (non-positive) model: a
   formula case is reported malformed until unit R8. A wrong version and wrong counts are
   reported after the cases. *)
Definition frontdoor_formula : formula :=
  fSum [:: 1]
    (fMul (fP [:: 1] [:: 0] [::])
          (fSum [:: 0] (fMul (fP [:: 2] [:: 0; 1] [::]) (fP [:: 0] [::] [::])))).

Definition frontdoor_model : model :=
  ([:: 2; 2; 2; 2], [:: [:: (1, 2); (1, 2)]], [:: [:: 0; 1]; [:: 0; 1]; [:: 0; 1; 1; 0]]).

Definition frontdoor_case : formula_case :=
  (0, (4, [:: (0, 1); (1, 2); (3, 0); (3, 2)], [:: 3]), [:: 0], [:: 2], frontdoor_formula,
   [:: frontdoor_model], true).

Theorem header_failures :
  corpus_failures 1 (1, 0, 1) [::] [::] [::] [:: frontdoor_case]
  = [:: (2, 0, 1, true, false); (3, 0, 1, false, false); (3, 1, 1, false, false)].
Proof. vm_compute. reflexivity. Qed.
