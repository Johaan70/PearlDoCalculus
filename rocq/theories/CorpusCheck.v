(* Phase V, unit V5, R7: the corpus checker for the d-separation and ID cases of
   rocq/CORPUS.md (format version 2). For every case it checks well-formedness (every
   condition of sections 1-4), computes the answer with the definitions of units R2 and
   R6 (d-separation: [corpus_dsep], equal to R2's [dsepb] and reflecting R2's [dsep];
   ID: [id_case_fast], equal to R6's [id_case_check]), and lists the cases that are
   malformed or disagree with their expected answer ([corpus_failures]). The corpus passes
   ([corpus_ok]) when the failures are exactly the negative controls, each a well-formed
   case that disagrees. Formula cases are reported as malformed until unit R8.
   Theorems: [dsep_answerP], [dsep_answer_dsepb], [id_answer_check] (the answers are
   those of R2 and R6), [corpus_ok_dsep], [corpus_ok_id], [corpus_ok_header] (what
   [corpus_ok] guarantees). Readings in rocq/DEFINITIONS.md, readings 62-66. *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq path.
From mathcomp Require Import fintype finset.
From PearlRocq Require Import Graph DSep DSepCheck DSepFast CorpusGraph IdAlgorithm IdFast.
From PearlRocq Require Import CorpusFormat.

Unset Printing Implicit Defensive.

(* An entry of the failure list: (kind, number, reason, expected, computed). Kind 0 is a
   d-separation case, 1 an ID case, 2 a formula case, 3 the header; reason 0 is
   "disagrees", 1 "malformed" (computed is then false), 2 is reserved for unit R8. *)
Notation failure := (nat * nat * nat * bool * bool)%type (only parsing).

(* The key (kind, number) of an entry. *)
Definition entry_key (f : failure) : nat * nat := (f.1.1.1.1, f.1.1.1.2).
Definition entry_keys (F : seq failure) : seq (nat * nat) := [seq entry_key f | f <- F].
Definition entry_reason (f : failure) : nat := f.1.1.2.

(* A vertex set of a graph with n vertices: strictly increasing, every vertex below n
   (CORPUS.md, section 1). *)
Definition vset_ok (n : nat) (s : seq nat) : bool := sorted ltn s && all (fun v => v < n) s.

(* The strict lexicographic order of edges (CORPUS.md, section 2). *)
Definition edge_lt (e f : nat * nat) : bool := (e.1 < f.1) || ((e.1 == f.1) && (e.2 < f.2)).

Definition disjoint_sets (s t : seq nat) : bool := all (fun v => v \notin t) s.

(* A well-formed graph (n, edges, latent), CORPUS.md, section 2: n >= 1, at most 12
   vertices (section 6, format version 2), every edge between two distinct vertices below
   n, the edges strictly increasing, latent a vertex set, no edge into a latent vertex,
   and no directed cycle (Graph.v [acyclic], by [corpus_acyclicP]). *)
Definition graph_ok (n : nat) (es : seq (nat * nat)) (L : seq nat) : bool :=
  [&& 0 < n, n <= 12, all (fun e => [&& e.1 < n, e.2 < n & e.1 != e.2]) es,
      sorted edge_lt es, vset_ok n L, all (fun e => e.2 \notin L) es
    & corpus_acyclic n es L].

Definition graph_n (g : graph) : nat := g.1.1.
Definition graph_edges (g : graph) : seq (nat * nat) := g.1.2.
Definition graph_latent (g : graph) : seq nat := g.2.

Definition graph_okb (g : graph) : bool := graph_ok (graph_n g) (graph_edges g) (graph_latent g).

(* The fields of a d-separation case (id, g, X, Y, Z, expected), CORPUS.md, section 3. *)
Definition dsep_id (c : dsep_case) : nat := c.1.1.1.1.1.
Definition dsep_graph (c : dsep_case) : graph := c.1.1.1.1.2.
Definition dsep_X (c : dsep_case) : seq nat := c.1.1.1.2.
Definition dsep_Y (c : dsep_case) : seq nat := c.1.1.2.
Definition dsep_Z (c : dsep_case) : seq nat := c.1.2.
Definition dsep_expected (c : dsep_case) : bool := c.2.

(* A well-formed d-separation case at position k (CORPUS.md, sections 1 and 3): its
   number is k, its graph is well-formed, X, Y and Z are pairwise disjoint vertex sets. *)
Definition dsep_ok (k : nat) (c : dsep_case) : bool :=
  let n := graph_n (dsep_graph c) in
  [&& dsep_id c == k, graph_okb (dsep_graph c), vset_ok n (dsep_X c), vset_ok n (dsep_Y c),
      vset_ok n (dsep_Z c), disjoint_sets (dsep_X c) (dsep_Y c),
      disjoint_sets (dsep_X c) (dsep_Z c) & disjoint_sets (dsep_Y c) (dsep_Z c)].

(* The computed answer: X and Y are d-separated by Z in the directed graph g, with all
   its vertices (Pearl09 Def. 1, p. 106; SP08 Def. 4, p. 1945). *)
Definition dsep_answer (c : dsep_case) : bool :=
  let g := dsep_graph c in
  corpus_dsep (graph_n g) (graph_edges g) (graph_latent g) (dsep_X c) (dsep_Y c) (dsep_Z c).

(* The fields of an ID case (id, g, X, Y, expected), CORPUS.md, section 4. *)
Definition id_id (c : id_case) : nat := c.1.1.1.1.
Definition id_graph (c : id_case) : graph := c.1.1.1.2.
Definition id_X (c : id_case) : seq nat := c.1.1.2.
Definition id_Y (c : id_case) : seq nat := c.1.2.
Definition id_expected (c : id_case) : bool := c.2.

(* A well-formed ID case at position k (CORPUS.md, sections 1 and 4): its number is k,
   its graph is well-formed, X and Y are vertex sets of observed vertices, Y is nonempty
   and disjoint from X. *)
Definition id_ok (k : nat) (c : id_case) : bool :=
  let g := id_graph c in
  [&& id_id c == k, graph_okb g, vset_ok (graph_n g) (id_X c), vset_ok (graph_n g) (id_Y c),
      id_Y c != [::], disjoint_sets (id_X c) (graph_latent g),
      disjoint_sets (id_Y c) (graph_latent g) & disjoint_sets (id_X c) (id_Y c)].

(* The computed answer: ID of SP08 Fig. 4 (p. 1952) returns an expression. *)
Definition id_answer (c : id_case) : bool := id_case_fast (id_graph c) (id_X c) (id_Y c).

(* The entries of one case at position k: none when it is well-formed and agrees. *)
Definition dsep_entry (k : nat) (c : dsep_case) : seq failure :=
  if dsep_ok k c then
    (if dsep_answer c == dsep_expected c then [::]
     else [:: (0, k, 0, dsep_expected c, dsep_answer c)])
  else [:: (0, k, 1, dsep_expected c, false)].

Definition id_entry (k : nat) (c : id_case) : seq failure :=
  if id_ok k c then
    (if id_answer c == id_expected c then [::]
     else [:: (1, k, 0, id_expected c, id_answer c)])
  else [:: (1, k, 1, id_expected c, false)].

(* Formula cases are checked from unit R8 on; until then each is reported malformed. *)
Definition formula_entry (k : nat) (c : formula_case) : seq failure := [:: (2, k, 1, c.2, false)].

Fixpoint dsep_fails (k : nat) (ds : seq dsep_case) : seq failure :=
  if ds is c :: ds' then dsep_entry k c ++ dsep_fails k.+1 ds' else [::].

Fixpoint id_fails (k : nat) (ics : seq id_case) : seq failure :=
  if ics is c :: ics' then id_entry k c ++ id_fails k.+1 ics' else [::].

Fixpoint formula_fails (k : nat) (fs : seq formula_case) : seq failure :=
  if fs is c :: fs' then formula_entry k c ++ formula_fails k.+1 fs' else [::].

(* The header (CORPUS.md, section 6): the version is 2, the counts are the lengths of
   the three lists. *)
Definition header_fails (version : nat) (counts : nat * nat * nat)
    (ds : seq dsep_case) (ics : seq id_case) (fs : seq formula_case) : seq failure :=
  (if version == 2 then [::] else [:: (3, 0, 1, false, false)])
  ++ (if counts == (size ds, size ics, size fs) then [::] else [:: (3, 1, 1, false, false)]).

(* The failures, in case order: d-separation, ID, formula cases, then the header. *)
Definition corpus_failures (version : nat) (counts : nat * nat * nat)
    (controls : seq (nat * nat)) (ds : seq dsep_case) (ics : seq id_case)
    (fs : seq formula_case) : seq failure :=
  dsep_fails 0 ds ++ id_fails 0 ics ++ formula_fails 0 fs ++ header_fails version counts ds ics fs.

(* The failures are exactly the controls, each a disagreement (reason 0). *)
Definition failures_ok (F : seq failure) (controls : seq (nat * nat)) : bool :=
  (entry_keys F == controls) && all (fun f => entry_reason f == 0) F.

(* The pass rule of CORPUS.md, section 6 (format version 2). *)
Definition corpus_ok (version : nat) (counts : nat * nat * nat)
    (controls : seq (nat * nat)) (ds : seq dsep_case) (ics : seq id_case)
    (fs : seq formula_case) : bool :=
  failures_ok (corpus_failures version counts controls ds ics fs) controls.

(* The answers are those of R2 and R6. *)
Theorem dsep_answerP i n es L X Y Z e :
  reflect (dsep (cgraph n es L) [set v | nat_of_ord v \in X] [set v | nat_of_ord v \in Y]
                [set v | nat_of_ord v \in Z])
          (dsep_answer (i, (n, es, L), X, Y, Z, e)).
Proof. exact: corpus_dsepP. Qed.

Theorem dsep_answer_dsepb i n es L X Y Z e :
  dsep_answer (i, (n, es, L), X, Y, Z, e)
  = dsepb (cgraph n es L) (ords n X) (ords n Y) (ords n Z).
Proof. exact: dsepf_dsepb. Qed.

Theorem id_answer_check i g X Y e : id_answer (i, g, X, Y, e) = id_case_check g X Y.
Proof. exact: id_case_fastE. Qed.

Theorem graph_ok_acyclic n es L : graph_ok n es L -> acyclic (cgraph n es L).
Proof. by case/and5P=> _ _ _ _ /and3P[_ _ /corpus_acyclicP]. Qed.

(* What [corpus_ok] guarantees. *)
Lemma dsep_entry_nil k c :
  dsep_entry k c = [::] -> dsep_ok k c /\ dsep_answer c = dsep_expected c.
Proof. by rewrite /dsep_entry; case: (dsep_ok k c) => //; case: eqP. Qed.

Lemma id_entry_nil k c :
  id_entry k c = [::] -> id_ok k c /\ id_answer c = id_expected c.
Proof. by rewrite /id_entry; case: (id_ok k c) => //; case: eqP. Qed.

Lemma dsep_entry_key k c f : f \in dsep_entry k c -> entry_key f = (0, k).
Proof.
rewrite /dsep_entry; case: (dsep_ok k c); last by rewrite mem_seq1 => /eqP ->.
by case: (_ == _); rewrite ?in_nil // mem_seq1 => /eqP ->.
Qed.

Lemma id_entry_key k c f : f \in id_entry k c -> entry_key f = (1, k).
Proof.
rewrite /id_entry; case: (id_ok k c); last by rewrite mem_seq1 => /eqP ->.
by case: (_ == _); rewrite ?in_nil // mem_seq1 => /eqP ->.
Qed.

Lemma dsep_fails_cons m c ds : dsep_fails m (c :: ds) = dsep_entry m c ++ dsep_fails m.+1 ds.
Proof. by []. Qed.

Lemma id_fails_cons m c ics : id_fails m (c :: ics) = id_entry m c ++ id_fails m.+1 ics.
Proof. by []. Qed.

Lemma mem_dsep_fails (dc : dsep_case) m ds k f : k < size ds ->
  f \in dsep_entry (m + k) (nth dc ds k) -> f \in dsep_fails m ds.
Proof.
elim: ds m k => [|c ds IH] m k; first by rewrite /= ?ltn0.
rewrite dsep_fails_cons mem_cat; case: k => [|k] kS fin.
  change (is_true (f \in dsep_entry (m + 0) c)) in fin.
  by rewrite addn0 in fin; rewrite fin.
change (is_true (f \in dsep_entry (m + k.+1) (nth dc ds k))) in fin.
rewrite -addSnnS in fin.
by rewrite (IH m.+1 k kS fin) orbT.
Qed.

Lemma mem_id_fails (ic : id_case) m ics k f : k < size ics ->
  f \in id_entry (m + k) (nth ic ics k) -> f \in id_fails m ics.
Proof.
elim: ics m k => [|c ics IH] m k; first by rewrite /= ?ltn0.
rewrite id_fails_cons mem_cat; case: k => [|k] kS fin.
  change (is_true (f \in id_entry (m + 0) c)) in fin.
  by rewrite addn0 in fin; rewrite fin.
change (is_true (f \in id_entry (m + k.+1) (nth ic ics k))) in fin.
rewrite -addSnnS in fin.
by rewrite (IH m.+1 k kS fin) orbT.
Qed.

(* A passing corpus: every d-separation case that is not a control is well-formed, and
   its computed answer is its expected answer. *)
Theorem corpus_ok_dsep (dc : dsep_case) v cn ctl ds ics fs k :
  corpus_ok v cn ctl ds ics fs -> k < size ds -> (0, k) \notin ctl ->
  dsep_ok k (nth dc ds k) /\ dsep_answer (nth dc ds k) = dsep_expected (nth dc ds k).
Proof.
move=> /andP[/eqP K _] kS nc; apply: dsep_entry_nil.
case E: (dsep_entry k (nth dc ds k)) => [//|f fs'].
have fin : f \in corpus_failures v cn ctl ds ics fs.
  rewrite /corpus_failures mem_cat; apply/orP; left.
  by apply: (mem_dsep_fails dc 0 ds k f kS); rewrite add0n E mem_head.
have Kf : entry_key f = (0, k) by apply: (dsep_entry_key k (nth dc ds k)); rewrite E mem_head.
case/negP: nc; rewrite -K -Kf; exact: (map_f entry_key fin).
Qed.

(* Likewise for the ID cases. *)
Theorem corpus_ok_id (ic : id_case) v cn ctl ds ics fs k :
  corpus_ok v cn ctl ds ics fs -> k < size ics -> (1, k) \notin ctl ->
  id_ok k (nth ic ics k) /\ id_answer (nth ic ics k) = id_expected (nth ic ics k).
Proof.
move=> /andP[/eqP K _] kS nc; apply: id_entry_nil.
case E: (id_entry k (nth ic ics k)) => [//|f fs'].
have fin : f \in corpus_failures v cn ctl ds ics fs.
  rewrite /corpus_failures !mem_cat; apply/orP; right; apply/orP; left.
  by apply: (mem_id_fails ic 0 ics k f kS); rewrite add0n E mem_head.
have Kf : entry_key f = (1, k) by apply: (id_entry_key k (nth ic ics k)); rewrite E mem_head.
case/negP: nc; rewrite -K -Kf; exact: (map_f entry_key fin).
Qed.

(* A passing corpus has version 2 and the right counts. *)
Theorem corpus_ok_header v cn ctl ds ics fs :
  corpus_ok v cn ctl ds ics fs -> v = 2 /\ cn = (size ds, size ics, size fs).
Proof.
move=> /andP[_]; rewrite /corpus_failures !all_cat => /and4P[_ _ _ H].
move: H; rewrite /header_fails all_cat.
by case: eqP => [-> | _]; case: eqP => [-> | _].
Qed.
