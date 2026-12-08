(* Phase V, unit V5, R6: the ID algorithm of SP08 Fig. 4 (p. 1952), lines 1-7, as a
   computable decision: one step of the algorithm ([id_step], the seven lines), the
   recursion ([ID], with fuel), the proof that the fuel never runs out ([ID_total],
   [ID_terminates]), the check [id_check], and its form on the corpus graphs of
   rocq/CORPUS.md, section 4 ([id_case_check], which rejects a graph whose latent
   vertices have parents, [latent_exogenousb]). Sources: rocq/SOURCES.md, sections
   R6.3-R6.5; readings in rocq/DEFINITIONS.md (readings 26, 28-32, 53, 55, 56, 58, 79). *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq path.
From PearlRocq Require Import MixedGraph.

Unset Printing Implicit Defensive.

(* What one line of Fig. 4 does: return an expression (lines 1 and 6), throw FAIL
   (line 5), or call ID recursively (lines 2, 3, 4 and 7). A call (V', X', Y') stands for
   ID(y', x', P', G_{V'}) on the induced subgraph G_{V'} (reading 53). Line 4 makes one
   call per c-component; its expression is the product of theirs, so it returns when
   every call returns, and FAIL propagates (SP08 p. 1952, caption of Fig. 4: "FAIL
   propagates through recursive calls like an exception"). *)
Inductive outcome := Returns | Fails | Calls of seq (seq nat * seq nat * seq nat).

(* S in line 5-7: the single c-component of G \ X ("if C(G \ X) = {S}"). *)
Definition S_of (G : mgraph) (V X : seq nat) : seq nat := head [::] (C G (diff V X)).

(* S' in line 7: the c-component of G that contains S ("(∃S′) S ⊂ S′ ∈ C(G)";
   reading 30). *)
Definition above (CG : seq (seq nat)) (S : seq nat) : seq nat :=
  head [::] [seq T <- CG | all (fun v => v \in T) S].

Definition S'_of (G : mgraph) (V X : seq nat) : seq nat := above (C G V) (S_of G V X).

(* W in line 3: W = (V \ X) \ An(Y)_{G_{X̄}}. *)
Definition W_of (G : mgraph) (V X Y : seq nat) : seq nat :=
  [seq v <- V | (v \notin X) && (v \notin An (bar G X) V Y)].

(* One step of ID(y, x, P, G) on G_V, SP08 Fig. 4 (p. 1952), with the line that applies
   (readings 26, 28-31):
   1 if x = ∅ return ∑_{v\y} P(v).
   2 if V \ An(Y)_G ≠ ∅ return ID(y, x ∩ An(Y)_G, ∑_{v\An(Y)_G} P, G_{An(Y)}).
   3 let W = (V \ X) \ An(Y)_{G_{X̄}}. if W ≠ ∅, return ID(y, x ∪ w, P, G).
   4 if C(G \ X) = {S_1, ..., S_k} return ∑_{v\(y∪x)} ∏_i ID(s_i, v \ s_i, P, G).
     if C(G \ X) = {S}
   5   if C(G) = {G}, throw FAIL(G, G ∩ S).
   6   if S ∈ C(G) return ∑_{s\y} ∏_{{i|V_i∈S}} P(v_i | v_π^{(i−1)}).
   7   if (∃S′) S ⊂ S′ ∈ C(G) return ID(y, x ∩ S′, ∏ ..., G_{S′}).
   P and the topological order π occur only in the returned expressions, so the step
   depends on G, X and Y alone (readings 28, 32). *)
Definition id_step (G : mgraph) (V X Y : seq nat) : nat * outcome :=
  if X == [::] then (1, Returns)
  else if has (fun v => v \notin An G V Y) V then
    (2, Calls [:: (An G V Y, [seq x <- X | x \in An G V Y], Y)])
  else if W_of G V X Y != [::] then (3, Calls [:: (V, X ++ W_of G V X Y, Y)])
  else if 1 < size (C G (diff V X)) then
    (4, Calls [seq (V, diff V s, s) | s <- C G (diff V X)])
  else if size (C G V) <= 1 then (5, Fails)
  else if S_of G V X \in C G V then (6, Returns)
  else (7, Calls [:: (S'_of G V X, [seq x <- X | x \in S'_of G V X], Y)]).

(* The result of line 4: every call returned (true), some call failed (false), or some
   call ran out of fuel (None, which [ID_total] excludes). *)
Definition all_some (rs : seq (option bool)) : option bool :=
  if all (fun r => r != None) rs then Some (all (fun r => r == Some true) rs) else None.

(* ID, recursively after Fig. 4: Some true when it returns an expression, Some false
   when it throws FAIL (line 5). The fuel k bounds the depth of the recursion; None only
   when it runs out, which [ID_total] excludes for k > mu V X (reading 55). *)
Fixpoint ID (k : nat) (G : mgraph) (V X Y : seq nat) : option bool :=
  if k is k'.+1 then
    match (id_step G V X Y).2 with
    | Returns => Some true
    | Fails => Some false
    | Calls cs => all_some [seq ID k' G c.1.1 c.1.2 c.2 | c <- cs]
    end
  else None.

(* The lines that fire, in the order of the recursion (a trace for the examples). *)
Fixpoint ID_lines (k : nat) (G : mgraph) (V X Y : seq nat) : seq nat :=
  if k is k'.+1 then
    (id_step G V X Y).1 ::
      (if (id_step G V X Y).2 is Calls cs then
         flatten [seq ID_lines k' G c.1.1 c.1.2 c.2 | c <- cs]
       else [::])
  else [::].

(* The termination measure: every recursive call decreases it (reading 55). *)
Definition mu (V X : seq nat) : nat := size V * size V + count (fun v => v \notin X) V.

Lemma mu_lt_size {V X V' X' : seq nat} : size V' < size V -> mu V' X' < mu V X.
Proof.
move=> lt; rewrite /mu.
apply: (@leq_trans (size V * size V)); last exact: leq_addr.
apply: (@leq_trans ((size V').+1 * (size V').+1)); last exact: (leq_mul lt lt).
rewrite mulSnr mulnSr addnS ltnS -addnA leq_add2l.
exact: leq_trans (count_size _ _) (leq_addr _ _).
Qed.

Lemma mu_line3 {G V X Y} : W_of G V X Y != [::] -> mu V (X ++ W_of G V X Y) < mu V X.
Proof.
rewrite /mu ltn_add2l; case E: (W_of G V X Y) => [//|w ws] _.
have : w \in W_of G V X Y by rewrite E mem_head.
rewrite /W_of mem_filter => /andP[/andP[wX _] wV].
have sub : forall y, y \notin X ++ w :: ws -> y \notin X.
  by move=> y; rewrite mem_cat negb_or => /andP[].
have Hw : ~~ (w \notin X ++ w :: ws) by rewrite negbK mem_cat mem_head orbT.
exact: (count_lt sub wV wX Hw).
Qed.

Lemma mu_line4 {G V X S} :
  S \in C G (diff V X) -> 1 < size (C G (diff V X)) -> mu V (diff V S) < mu V X.
Proof.
move=> SC C2; rewrite /mu ltn_add2l.
have -> : count (fun v => v \notin diff V S) V = count (fun v => v \in S) V.
  by apply: eq_in_count => v vV /=; rewrite mem_diff vV andbT negbK.
have [v vVX vS] := C_proper SC C2.
move: (vVX); rewrite mem_diff => /andP[vX vV].
have sub : forall u, u \in S -> u \notin X.
  by move=> u /(C_in SC); rewrite mem_diff => /andP[].
exact: (count_lt sub vV vX vS).
Qed.

Lemma mu_line7 {G V} X : 1 < size (C G V) -> size (S'_of G V X) < size V.
Proof.
move=> C2; rewrite /S'_of /above.
case E: [seq T <- C G V | all (fun v => v \in T) (S_of G V X)] => [|T Ts] /=.
  exact: leq_trans (ltnW C2) (C_size G V).
have : T \in [seq T <- C G V | all (fun v => v \in T) (S_of G V X)] by rewrite E mem_head.
by rewrite mem_filter => /andP[_ TC]; exact: C_lt TC C2.
Qed.

Lemma all1 {T : Type} (a : pred T) t : a t -> all a [:: t].
Proof. by rewrite /= andbT. Qed.

(* Every recursive call of a step decreases the measure. *)
Lemma id_step_dec G V X Y cs :
  (id_step G V X Y).2 = Calls cs -> all (fun c => mu c.1.1 c.1.2 < mu V X) cs.
Proof.
rewrite /id_step; case: ifP => _; first by move=> /=.
case: ifP => [H2 /= [<-] | _].
  by apply: all1; exact: mu_lt_size (An_size H2).
case: ifP => [H3 /= [<-] | _].
  by apply: all1; exact: mu_line3 H3.
case: ifP => [H4 /= [<-] | _].
  by rewrite all_map; apply/allP => s sC; exact: mu_line4 sC H4.
case: ifP => [_ | /negbT H5]; first by move=> /=.
rewrite -ltnNge in H5.
case: ifP => _; first by move=> /=.
move=> /= [<-]; apply: all1.
exact: mu_lt_size (mu_line7 X H5).
Qed.

Lemma ID_S k G V X Y : ID k.+1 G V X Y =
  match (id_step G V X Y).2 with
  | Returns => Some true
  | Fails => Some false
  | Calls cs => all_some [seq ID k G c.1.1 c.1.2 c.2 | c <- cs]
  end.
Proof. by []. Qed.

Definition defined (o : option bool) : bool := if o is Some _ then true else false.

Lemma all_some_defined rs : all defined rs -> defined (all_some rs).
Proof.
rewrite /all_some => H; suff -> : all (fun r => r != None) rs by [].
by apply/allP => r /(allP H); case: r.
Qed.

(* Termination: with fuel above the measure, ID returns or fails, never runs out. *)
Theorem ID_total k G V X Y : mu V X < k -> defined (ID k G V X Y).
Proof.
elim: k G V X Y => [|k IH] G V X Y; first by rewrite ltn0.
rewrite ltnS => lt; rewrite ID_S.
have := id_step_dec G V X Y.
case: (id_step G V X Y) => l [||cs] // /(_ cs erefl) dec.
change (defined (all_some [seq ID k G c.1.1 c.1.2 c.2 | c <- cs])).
apply: all_some_defined; rewrite all_map; apply/allP => c cin.
exact: IH _ _ _ _ (leq_trans (allP dec c cin) lt).
Qed.

(* The fuel of the check: one more than the largest value of the measure on G_V. *)
Definition fuel (V : seq nat) : nat := (size V * size V + size V).+1.

Theorem ID_terminates G V X Y : defined (ID (fuel V) G V X Y).
Proof.
apply: ID_total; rewrite /mu /fuel ltnS leq_add2l.
exact: count_size.
Qed.

(* The ID check: true when ID(y, x, P, G_V) returns an expression, false when it throws
   FAIL at line 5 (SP08 Theorem 18, p. 1953: "ID is complete"; Theorem 38, p. 1970:
   "Whenever ID returns an expression for P_x(y), it is correct"). *)
Definition id_check (G : mgraph) (V X Y : seq nat) : bool := ID (fuel V) G V X Y == Some true.

Theorem id_check_false G V X Y : ~~ id_check G V X Y -> ID (fuel V) G V X Y = Some false.
Proof.
rewrite /id_check; have := ID_terminates G V X Y.
by case: (ID (fuel V) G V X Y) => [[]|].
Qed.

(* No latent vertex has a parent: no edge (a, b) of es ends in a vertex of L. This is the
   condition under which [projection] is the latent projection (MixedGraph.v; RERS
   Def. A.2, Suppl. p. 3; rocq/CORPUS.md, section 2), and R3's [latent_exogenous] on the
   corpus graph (Model.v; RERS p. 344, SP08 Def. 1, p. 1943; reading 12; reflection
   lemma [latent_exogenousbP] in CorpusCheck.v). *)
Definition latent_exogenousb (es : seq (nat * nat)) (L : seq nat) : bool :=
  all (fun e => e.2 \notin L) es.

(* The ID case of the corpus (rocq/CORPUS.md, section 4): ID run on the mixed graph of
   g = (n, edges, latent) (its latent projection, section 2) with the sets Y and X. The
   input is rejected (None) when a latent vertex has a parent, since the mixed graph is
   then not the latent projection; otherwise the answer is Some b, b true when ID returns
   an expression and false when it fails (reading 79). *)
Definition id_case_check (g : nat * seq (nat * nat) * seq nat) (X Y : seq nat)
    : option bool :=
  let: (n, es, L) := g in
  if latent_exogenousb es L then Some (id_check (projection es L) (observed_of n L) X Y)
  else None.

Lemma id_case_checkE n es L X Y :
  id_case_check (n, es, L) X Y =
  if latent_exogenousb es L then Some (id_check (projection es L) (observed_of n L) X Y)
  else None.
Proof. by []. Qed.

(* A rejection is exactly a latent vertex with a parent. *)
Theorem id_case_check_rejected n es L X Y :
  (id_case_check (n, es, L) X Y == None) = ~~ latent_exogenousb es L.
Proof. by rewrite id_case_checkE; case: (latent_exogenousb es L). Qed.
