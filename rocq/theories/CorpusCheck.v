(* Phase V, unit V5, R7 and R8: the corpus checker for rocq/CORPUS.md (format version 2).
   For every case it checks well-formedness (every condition of sections 1-5), computes
   the answer with the definitions of units R2, R6 and R8 (d-separation: [corpus_dsep],
   equal to R2's [dsepb] and reflecting R2's [dsep]; ID: [id_case_fast], equal to R6's
   [id_case_check]; formulas: [model_eval] of FormulaSem.v over the rationals Q, whose
   P_x(w) is R3's [Pdo] over a number field, FormulaLink.v and FormulaFast.v), and lists
   the cases that are malformed or disagree with their expected answer
   ([corpus_failures]). The corpus passes ([corpus_ok]) when the failures are exactly the
   negative controls, each a well-formed case that disagrees. [formula_details] gives,
   for every failing formula case, the values at one environment.
   Theorems: [dsep_answerP], [dsep_answer_dsepb], [id_answer_check] (the answers are
   those of R2 and R6), [latent_exogenousbP], [graph_ok_accepted], [id_ok_accepted] (a
   well-formed graph is never rejected by the ID entry point), [corpus_ok_dsep], [corpus_ok_id], [corpus_ok_formula],
   [corpus_ok_header] (what [corpus_ok] guarantees). Readings in rocq/DEFINITIONS.md,
   readings 62-66 and 67-76. *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq path.
From mathcomp Require Import fintype finset.
From PearlRocq Require Import Graph Model DSep DSepCheck DSepFast CorpusGraph MixedGraph.
From PearlRocq Require Import IdAlgorithm IdFast.
From PearlRocq Require Import CorpusFormat FormulaSem FormulaQ.

Unset Printing Implicit Defensive.

(* An entry of the failure list: (kind, number, reason, expected, computed). Kind 0 is a
   d-separation case, 1 an ID case, 2 a formula case, 3 the header; reason 0 is
   "disagrees", 1 "malformed" (computed is then false), 2 "a zero denominator was met"
   (formula cases only; computed is then whether the values agreed). *)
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
   n, the edges strictly increasing, latent a vertex set, no edge into a latent vertex
   (IdAlgorithm.v [latent_exogenousb], the condition of the ID entry point), and no
   directed cycle (Graph.v [acyclic], by [corpus_acyclicP]). *)
Definition graph_ok (n : nat) (es : seq (nat * nat)) (L : seq nat) : bool :=
  [&& 0 < n, n <= 12, all (fun e => [&& e.1 < n, e.2 < n & e.1 != e.2]) es,
      sorted edge_lt es, vset_ok n L, latent_exogenousb es L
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

(* The computed answer: Some true when ID of SP08 Fig. 4 (p. 1952) returns an expression,
   Some false when it fails, None when the graph is rejected (a latent vertex has a
   parent; reading 79), which a well-formed case excludes ([id_ok_accepted]). *)
Definition id_answer (c : id_case) : option bool :=
  id_case_fast (id_graph c) (id_X c) (id_Y c).

(* The entries of one case at position k: none when it is well-formed and agrees. *)
Definition dsep_entry (k : nat) (c : dsep_case) : seq failure :=
  if dsep_ok k c then
    (if dsep_answer c == dsep_expected c then [::]
     else [:: (0, k, 0, dsep_expected c, dsep_answer c)])
  else [:: (0, k, 1, dsep_expected c, false)].

Definition id_entry (k : nat) (c : id_case) : seq failure :=
  if id_ok k c then
    (if id_answer c == Some (id_expected c) then [::]
     else [:: (1, k, 0, id_expected c, odflt false (id_answer c))])
  else [:: (1, k, 1, id_expected c, false)].

(* The fields of a formula case (id, g, X, Y, f, models, expected), CORPUS.md 5.4. *)
Definition fc_id (c : formula_case) : nat := c.1.1.1.1.1.1.
Definition fc_graph (c : formula_case) : graph := c.1.1.1.1.1.2.
Definition fc_X (c : formula_case) : seq nat := c.1.1.1.1.2.
Definition fc_Y (c : formula_case) : seq nat := c.1.1.1.2.
Definition fc_formula (c : formula_case) : formula := c.1.1.2.
Definition fc_models (c : formula_case) : seq model := c.1.2.
Definition fc_expected (c : formula_case) : bool := c.2.

(* A well-formed formula case at position k (CORPUS.md 5.1-5.4, as amended for R8): its
   number is k, its graph is well-formed, X and Y are sets of observed vertices, Y is
   nonempty and disjoint from X; the sets of every fP and fSum are sets of observed
   vertices, those of an fP pairwise disjoint; the free vertices of f are observed; there
   is at least one model, and every model is a model of g. Positivity is checked on
   evaluation ([formula_entry]; reading 73). *)
Definition formula_ok (k : nat) (c : formula_case) : bool :=
  let g := fc_graph c in
  let n := graph_n g in let L := graph_latent g in
  [&& fc_id c == k, graph_okb g, obs_set n L (fc_X c), obs_set n L (fc_Y c),
      fc_Y c != [::], disj (fc_X c) (fc_Y c), formula_wf n L (fc_formula c),
      all (fun v => (v < n) && (v \notin L)) (free_vs (fc_formula c)),
      fc_models c != [::] & all (model_okb g) (fc_models c)].

(* The evaluation of every model of the case, over the rationals. *)
Definition fc_evals (c : formula_case) : seq (bool * seq (result qnum)) :=
  [seq model_eval Qops (fc_graph c) (fc_X c) (fc_Y c) (fc_formula c) m | m <- fc_models c].

(* A zero denominator was met; every model is positive; the values agree everywhere. *)
Definition evals_zero (evs : seq (bool * seq (result qnum))) : bool :=
  has (fun ev => has (fun r : result qnum => r.1.2) ev.2) evs.
Definition evals_pos (evs : seq (bool * seq (result qnum))) : bool := all (fun ev => ev.1) evs.
Definition evals_agree (evs : seq (bool * seq (result qnum))) : bool :=
  all (fun ev => all (fun r : result qnum => r.2) ev.2) evs.

(* The computed answer of a formula case (CORPUS.md 5.4): in every model, at all values
   of X, Y and of the other free vertices of f, the value of f equals P_x(y). *)
Definition formula_answer (c : formula_case) : bool := evals_agree (fc_evals c).

(* The entry of a formula case: malformed (reason 1) when it is not well-formed; a zero
   denominator (reason 2) when one was met in any model, before the positivity of the
   models is looked at; malformed when a model is not positive; otherwise none when the
   computed answer is the expected one (reading 73). *)
Definition entry_of (k : nat) (e : bool) (evs : seq (bool * seq (result qnum))) : seq failure :=
  if evals_zero evs then [:: (2, k, 2, e, evals_agree evs)]
  else if ~~ evals_pos evs then [:: (2, k, 1, e, false)]
  else if evals_agree evs == e then [::]
  else [:: (2, k, 0, e, evals_agree evs)].

Definition formula_entry (k : nat) (c : formula_case) : seq failure :=
  if formula_ok k c then entry_of k (fc_expected c) (fc_evals c)
  else [:: (2, k, 1, fc_expected c, false)].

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

(* ---------------------------------------------------------------------------- *)
(* The details of the failing formula cases.                                    *)

(* An entry of the details: (case number, model index, values of the environment,
   value of f, P_x(y)), all integers; the values of the environment are those of X, then
   of Y, then of the other free vertices of f, each in increasing order of the vertex;
   the two rationals are (numerator, denominator) in lowest terms (reading 74). *)
Notation detail := (znum * znum * seq znum * (znum * znum) * (znum * znum))%type (only parsing).

Definition indexed (evs : seq (bool * seq (result qnum))) : seq (nat * result qnum) :=
  flatten [seq [seq (p.1, r) | r <- p.2.2] | p <- zip (iota 0 (size evs)) evs].

Definition mk_detail (k : nat) (ir : nat * result qnum) : detail :=
  let r := ir.2 in
  (z_of_nat k, z_of_nat ir.1, [seq z_of_nat a | a <- r.1.1.1.1], q_pair r.1.1.1.2,
   q_pair r.1.1.2).

(* One entry for a well-formed formula case that fails with reason 0 or 2: at the first
   environment (models in order, environments in mixed-radix order) where a zero
   denominator was met or the values differ, or else at the first environment. *)
Definition details_of (k : nat) (e : bool) (evs : seq (bool * seq (result qnum))) : seq detail :=
  if evals_zero evs || (evals_pos evs && (evals_agree evs != e)) then
    let l := indexed evs in
    if [seq ir <- l | ir.2.1.2 || ~~ ir.2.2] ++ l is ir :: _ then [:: mk_detail k ir]
    else [::]
  else [::].

Definition case_details (k : nat) (c : formula_case) : seq detail :=
  if formula_ok k c then details_of k (fc_expected c) (fc_evals c) else [::].

Fixpoint details_from (k : nat) (fs : seq formula_case) : seq detail :=
  if fs is c :: fs' then case_details k c ++ details_from k.+1 fs' else [::].

(* The details of the failing formula cases, in case order (the same six arguments as
   [corpus_failures]). *)
Definition formula_details (version : nat) (counts : nat * nat * nat)
    (controls : seq (nat * nat)) (ds : seq dsep_case) (ics : seq id_case)
    (fs : seq formula_case) : seq detail :=
  details_from 0 fs.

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

(* The condition of the ID entry point is R3's [latent_exogenous] (Model.v, reading 12) on
   the corpus graph, when its edges join vertices below n. *)
Theorem latent_exogenousbP n es L :
  all (fun e => (e.1 < n) && (e.2 < n)) es ->
  reflect (latent_exogenous (cgraph n es L)) (latent_exogenousb es L).
Proof.
move=> En; apply: (iffP allP) => [H | H [a b] ees].
- apply/forall_inP => l; rewrite cgraph_latent => lL.
  apply/eqP/setP => u; rewrite in_set0 in_pa cgraph_edge.
  apply/negbTE/negP => ul.
  by move: (H _ ul); rewrite /= lL.
- have /andP[an bn] : (a < n) && (b < n) := allP En _ ees.
  rewrite /=; apply/negP => bL.
  have lat : Ordinal bn \in latent (cgraph n es L) by rewrite cgraph_latent; exact: bL.
  have pe : Ordinal an \in pa (cgraph n es L) (Ordinal bn).
    by rewrite in_pa cgraph_edge; exact: ees.
  by move/forall_inP/(_ _ lat)/eqP: H => P0; rewrite P0 in_set0 in pe.
Qed.

(* A well-formed graph is accepted by the ID entry point, and its latent vertices have no
   parents in the sense of R3. *)
Theorem graph_ok_accepted n es L X Y :
  graph_ok n es L ->
  latent_exogenous (cgraph n es L) /\
  id_case_check (n, es, L) X Y
  = Some (id_check (projection es L) (observed_of n L) X Y).
Proof.
case/and5P=> _ _ Ee _ /and3P[_ LE _].
have En : all (fun e => (e.1 < n) && (e.2 < n)) es.
  apply/allP => e /(allP Ee) /and3P[e1 e2 _].
  by apply/andP; split; [exact: e1 | exact: e2].
split; first exact: (elimT (latent_exogenousbP n es L En) LE).
by rewrite id_case_checkE LE.
Qed.

Theorem id_ok_accepted k c : id_ok k c -> id_answer c != None.
Proof.
case: c => [[[[i [[n es] L]] X] Y] e] /and3P[_ G _].
have [_ E] := graph_ok_accepted n es L X Y G.
change (id_case_fast (n, es, L) X Y != None).
by rewrite id_case_fastE E.
Qed.

(* What [corpus_ok] guarantees. *)
Lemma dsep_entry_nil k c :
  dsep_entry k c = [::] -> dsep_ok k c /\ dsep_answer c = dsep_expected c.
Proof. by rewrite /dsep_entry; case: (dsep_ok k c) => //; case: eqP. Qed.

Lemma id_entry_nil k c :
  id_entry k c = [::] -> id_ok k c /\ id_answer c = Some (id_expected c).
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

Lemma formula_entry_nil k c :
  formula_entry k c = [::] ->
  [/\ formula_ok k c, ~~ evals_zero (fc_evals c), evals_pos (fc_evals c)
     & formula_answer c = fc_expected c].
Proof.
rewrite /formula_entry /entry_of /formula_answer; case: (formula_ok k c) => //.
case: (evals_zero _) => //; case: (evals_pos _) => //=; by case: eqP.
Qed.

Lemma formula_entry_key k c f : f \in formula_entry k c -> entry_key f = (2, k).
Proof.
rewrite /formula_entry /entry_of; case: (formula_ok k c); last by rewrite mem_seq1 => /eqP ->.
case: (evals_zero _); first by rewrite mem_seq1 => /eqP ->.
case: (evals_pos _) => /=; last by rewrite mem_seq1 => /eqP ->.
by case: (_ == _); rewrite ?in_nil // mem_seq1 => /eqP ->.
Qed.

Lemma formula_fails_cons m c fs :
  formula_fails m (c :: fs) = formula_entry m c ++ formula_fails m.+1 fs.
Proof. by []. Qed.

Lemma mem_formula_fails (fc : formula_case) m fs k f : k < size fs ->
  f \in formula_entry (m + k) (nth fc fs k) -> f \in formula_fails m fs.
Proof.
elim: fs m k => [|c fs IH] m k; first by rewrite /= ?ltn0.
rewrite formula_fails_cons mem_cat; case: k => [|k] kS fin.
  change (is_true (f \in formula_entry (m + 0) c)) in fin.
  by rewrite addn0 in fin; rewrite fin.
change (is_true (f \in formula_entry (m + k.+1) (nth fc fs k))) in fin.
rewrite -addSnnS in fin.
by rewrite (IH m.+1 k kS fin) orbT.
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
  id_ok k (nth ic ics k) /\ id_answer (nth ic ics k) = Some (id_expected (nth ic ics k)).
Proof.
move=> /andP[/eqP K _] kS nc; apply: id_entry_nil.
case E: (id_entry k (nth ic ics k)) => [//|f fs'].
have fin : f \in corpus_failures v cn ctl ds ics fs.
  rewrite /corpus_failures !mem_cat; apply/orP; right; apply/orP; left.
  by apply: (mem_id_fails ic 0 ics k f kS); rewrite add0n E mem_head.
have Kf : entry_key f = (1, k) by apply: (id_entry_key k (nth ic ics k)); rewrite E mem_head.
case/negP: nc; rewrite -K -Kf; exact: (map_f entry_key fin).
Qed.

(* Likewise for the formula cases: every formula case that is not a control is
   well-formed, met no zero denominator, has positive models only, and its computed answer
   (over Q) is its expected answer. *)
Theorem corpus_ok_formula (fc : formula_case) v cn ctl ds ics fs k :
  corpus_ok v cn ctl ds ics fs -> k < size fs -> (2, k) \notin ctl ->
  [/\ formula_ok k (nth fc fs k), ~~ evals_zero (fc_evals (nth fc fs k)),
     evals_pos (fc_evals (nth fc fs k))
     & formula_answer (nth fc fs k) = fc_expected (nth fc fs k)].
Proof.
move=> /andP[/eqP K _] kS nc; apply: formula_entry_nil.
case E: (formula_entry k (nth fc fs k)) => [//|f fs'].
have fin : f \in corpus_failures v cn ctl ds ics fs.
  rewrite /corpus_failures !mem_cat; apply/orP; right; apply/orP; right; apply/orP; left.
  by apply: (mem_formula_fails fc 0 fs k f kS); rewrite add0n E mem_head.
have Kf : entry_key f = (2, k).
  by apply: (formula_entry_key k (nth fc fs k)); rewrite E mem_head.
case/negP: nc; rewrite -K -Kf; exact: (map_f entry_key fin).
Qed.

(* A passing corpus has version 2 and the right counts. *)
Theorem corpus_ok_header v cn ctl ds ics fs :
  corpus_ok v cn ctl ds ics fs -> v = 2 /\ cn = (size ds, size ics, size fs).
Proof.
move=> /andP[_]; rewrite /corpus_failures /header_fails !all_cat => /and5P[_ _ _].
by case: eqP => [-> | _]; case: eqP => [-> | _].
Qed.
