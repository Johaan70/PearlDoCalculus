(* Phase V, unit V5, R8: the semantics of the formula cases of rocq/CORPUS.md (sections 5.2
   to 5.4), as computable code over a record of field operations ([fops]), so that the same
   code runs over Stdlib's rationals in the corpus check (FormulaQ.v) and over a MathComp
   number field in proofs (FormulaLink.v, FormulaFast.v).
   * The model (SP08 Def. 1, p. 1943): the background variables are the latent vertices,
     with independent laws; every observed vertex has a function table over its parents.
   * The background law P(u) = ∏ P(u_i) (SP08 p. 1944): [PuF].
   * The solution of the submodel M_x (SP06 p. 3; Pearl09 pp. 107-108): [csol], computed
     in one pass along a topological order ([kahn], checked by [topo_ok]), or, should the
     order not be valid, by n rounds of the equations.
   * P_x(w) = ∑_{u : the solution of M_x at u agrees with w} P(u) (SP08 p. 1944; Pearl09
     eq. (7), p. 108): [px_def], the direct definition.
   * The formula's value at an environment (CORPUS.md 5.3; SP08 p. 1953 for
     P(y | z, do(x)) = P_x(y, z) / P_x(z)): [feval], the direct definition.
   The shortcuts used by the check ([ptab], [ptab_of], [compile], [ceval]) are proved equal
   to the direct definitions in FormulaFast.v. Readings 67-76 in rocq/DEFINITIONS.md. *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq path.
From Stdlib Require Import BinNat.
From PearlRocq Require Import CorpusFormat.

Unset Printing Implicit Defensive.

(* ---------------------------------------------------------------------------- *)
(* The field operations.                                                        *)

(* A record of field operations on a carrier F: zero, one, sum, product, quotient
   (with q / 0 = 0, CORPUS.md 5.3), the test for zero, equality, and the quotient a / b
   of two natural numbers in binary ([frat]). The rationals (FormulaQ.v) and every
   MathComp number field (FormulaLink.v) are instances. *)
Record fops (F : Type) := FOps {
  fzero : F; fone : F;
  fadd : F -> F -> F; fmul : F -> F -> F; fdiv : F -> F -> F;
  fis0 : F -> bool; feq : F -> F -> bool;
  frat : N -> N -> F
}.
Arguments FOps {F}.
Arguments fzero {F}. Arguments fone {F}. Arguments fadd {F}. Arguments fmul {F}.
Arguments fdiv {F}. Arguments fis0 {F}. Arguments feq {F}. Arguments frat {F}.

Section Lists.
Context {F : Type} (o : fops F).
Definition fsum (l : seq F) : F := foldr (fadd o) (fzero o) l.
Definition fprod (l : seq F) : F := foldr (fmul o) (fone o) l.
(* A corpus rational (num, den) in the field (CORPUS.md, section 1). *)
Definition lawval (q : rational) : F := frat o (N.of_nat q.1) (N.of_nat q.2).
End Lists.

(* Sums and products of binary natural numbers. *)
Definition N1 : N := Npos xH.
Definition sumN (l : seq N) : N := foldr N.add N0 l.
Definition prodN (l : seq N) : N := foldr N.mul N1 l.
Arguments sumN : simpl never.
Arguments prodN : simpl never.
Arguments fsum : simpl never.
Arguments fprod : simpl never.

(* ---------------------------------------------------------------------------- *)
(* Assignments of values to lists of vertices.                                  *)

(* All value lists for vertices with the cardinalities cs, in mixed-radix order, the
   last vertex varying fastest (CORPUS.md, section 1). *)
Fixpoint assigns (cs : seq nat) : seq (seq nat) :=
  if cs is c :: cs' then [seq i :: s | i <- iota 0 c, s <- assigns cs'] else [:: [::]].

(* The mixed-radix index of the values vs (CORPUS.md, section 1): the position of vs in
   [assigns cs] ([nth_assigns_mr], FormulaFast.v). *)
Fixpoint mr (cs vs : seq nat) : nat :=
  match cs, vs with
  | c :: cs', v :: vs' => v * foldr muln 1 cs' + mr cs' vs'
  | _, _ => 0
  end.

(* An environment is a list of values indexed by vertex (unbound vertices read 0). The
   environment s with the vertices Vs set to the values vals (CORPUS.md 5.3: "the
   values in s replace those in σ on Vs"). *)
Definition upd_env (s Vs vals : seq nat) : seq nat :=
  foldl (fun s p => set_nth 0 s p.1 p.2) s (zip Vs vals).
Arguments upd_env : simpl never.

(* The values of the environment s on the vertices Vs. *)
Definition restr (s Vs : seq nat) : seq nat := [seq nth 0 s v | v <- Vs].

(* Two environments agree on the vertices W. *)
Definition agreel (W a b : seq nat) : bool := all (fun v => nth 0 a v == nth 0 b v) W.

(* ---------------------------------------------------------------------------- *)
(* Graphs and models (CORPUS.md, sections 2 and 5.2).                           *)

(* The largest value of vertex v: card(v) - 1 (values 0, ..., card(v) - 1). *)
Definition cv (card : seq nat) (v : nat) : nat := (nth 1 card v).-1.
Definition cards (card : seq nat) (Vs : seq nat) : seq nat := [seq (cv card v).+1 | v <- Vs].
(* A value outside the value set of v is read as 0 (it never occurs in a well-formed
   model; reading 68). *)
Definition clamp (card : seq nat) (v k : nat) : nat := if k < (cv card v).+1 then k else 0.

(* The parents of v, in increasing order (CORPUS.md 5.2: "p_1 < ... < p_k"). *)
Definition parents (n : nat) (es : seq (nat * nat)) (v : nat) : seq nat :=
  [seq p <- iota 0 n | (p, v) \in es].
Definition observed_vs (n : nat) (L : seq nat) : seq nat := [seq v <- iota 0 n | v \notin L].

(* The law of a latent vertex, (num_e, den_e) for its values e, over a common denominator
   D, the least common multiple of the den_e: the weight of e is num_e · (D / den_e). The
   law sums to exactly 1 when the weights sum to D (reading 69). *)
Definition law_den (law : seq rational) : N := foldr (fun q d => N.lcm (N.of_nat q.2) d) N1 law.
Definition law_wt (D : N) (q : rational) : N := N.mul (N.of_nat q.1) (N.div D (N.of_nat q.2)).
Definition law_wts (law : seq rational) : seq N := [seq law_wt (law_den law) q | q <- law].
Definition law_ok (k : nat) (law : seq rational) : bool :=
  [&& size law == k, all (fun q => 0 < q.2) law & N.eqb (sumN (law_wts law)) (law_den law)].

(* A topological order: every vertex after its parents. [chk seen ord]: the parents of
   each vertex of ord are seen before it. *)
Fixpoint chk (P : nat -> seq nat) (seen ord : seq nat) : bool :=
  if ord is v :: r then all (fun p => p \in seen) (P v) && chk P (v :: seen) r else true.

Definition topo_ok (n : nat) (pl : seq (seq nat)) (ord : seq nat) : bool :=
  [&& uniq ord, all (fun v => v < n) ord, all (fun v => v \in ord) (iota 0 n)
    & chk (fun v => nth [::] pl v) [::] ord].

(* Kahn's rounds: add every vertex whose parents are all in the order. *)
Definition kahn_round (n : nat) (pl : seq (seq nat)) (acc : seq nat) : seq nat :=
  acc ++ [seq v <- iota 0 n | (v \notin acc) && all (fun p => p \in acc) (nth [::] pl v)].
Definition kahn (n : nat) (pl : seq (seq nat)) : seq nat := iter n (kahn_round n pl) [::].

(* A model of a graph prepared for the computation: the parents, tables and laws of every
   vertex, the common denominator D of the background law, the topological order, and the
   background assignments with their weights ([PuF] is weight / D, FormulaFast.v). *)
Record cmodel := CModel {
  c_n : nat; c_L : seq nat; c_card : seq nat;
  c_pl : seq (seq nat); c_tabs : seq (seq nat); c_lawr : seq (seq rational);
  c_D : N; c_ord : seq nat; c_topo : bool; c_bgw : seq (seq nat * N)
}.

Definition cm_of (g : graph) (m : model) : cmodel :=
  let: (n, es, L) := g in
  let: (card, laws, tables) := m in
  let obs := observed_vs n L in
  let pl := [seq parents n es v | v <- iota 0 n] in
  let wl := [seq law_wts (nth [::] laws (index v L)) | v <- iota 0 n] in
  let ord := kahn n pl in
  CModel n L card pl [seq nth [::] tables (index v obs) | v <- iota 0 n]
    [seq nth [::] laws (index v L) | v <- iota 0 n]
    (prodN [seq law_den (nth [::] laws (index l L)) | l <- L]) ord (topo_ok n pl ord)
    [seq (s, prodN [seq nth N0 (nth [::] wl l) (nth 0 s l) | l <- L])
    | s <- assigns [seq (if v \in L then cv card v else 0).+1 | v <- iota 0 n]].

Section Semantics.
Variable c : cmodel.

Definition pars (v : nat) : seq nat := nth [::] (c_pl c) v.
Definition tabv (v : nat) : seq nat := nth [::] (c_tabs c) v.
Definition ccards (Vs : seq nat) : seq nat := cards (c_card c) Vs.

(* The background assignments u: a value for every latent vertex, 0 for the others
   (SP08 p. 1944, "u"). *)
Definition bgcards : seq nat :=
  [seq (if v \in c_L c then cv (c_card c) v else 0).+1 | v <- iota 0 (c_n c)].

(* The value of vertex v in the submodel M_x at the background s, from the values a of
   its parents (SP06 p. 3, "F_x"): x(v) if v is in Xs; s(v) if v is latent; otherwise
   the table of v at the mixed-radix index of the parents' values (CORPUS.md 5.2). *)
Definition cval (Xs x s : seq nat) (a : seq nat) (v : nat) : nat :=
  clamp (c_card c) v
    (if v \in Xs then nth 0 x v
     else if v \in c_L c then nth 0 s v
     else nth 0 (tabv v) (mr (ccards (pars v)) (restr a (pars v)))).

Definition one_pass (Fv : seq nat -> nat -> nat) (ord a : seq nat) : seq nat :=
  foldl (fun a v => set_nth 0 a v (Fv a v)) a ord.
Definition jstep (Fv : seq nat -> nat -> nat) (a : seq nat) : seq nat :=
  [seq Fv a v | v <- iota 0 (c_n c)].

(* The solution of M_x at the background s (CORPUS.md 5.2: "computed along any topological
   order"; SP08 Def. 1, "⋃F is a function from U to V"). *)
Definition csol (Xs x s : seq nat) : seq nat :=
  if c_topo c then one_pass (cval Xs x s) (c_ord c) s
  else iter (c_n c) (jstep (cval Xs x s)) s.

(* P(u) = ∏ P(u_i) over the latent vertices (SP08 p. 1944). *)
Definition PuF {F} (o : fops F) (s : seq nat) : F :=
  fprod o [seq lawval o (nth (0, 1) (nth [::] (c_lawr c) l) (nth 0 s l)) | l <- c_L c].

(* P_x(w): the probability that the solution of M_x agrees with w on W (SP08 p. 1944;
   Pearl09 eq. (7), p. 108). The direct definition. *)
Definition px_def {F} (o : fops F) (Xs x W w : seq nat) : F :=
  fsum o [seq PuF o s | s <- assigns bgcards & agreel W (csol Xs x s) w].

(* The shortcut: the observed part of the solution of M_x at every background ([omask]),
   with the weights of equal solutions added ([ptab]); P_x(w) is the sum of the weights
   that agree with w, over D ([px_fast]). *)
Definition omask (a : seq nat) : seq nat :=
  [seq (if v \in c_L c then 0 else nth 0 a v) | v <- iota 0 (c_n c)].

Fixpoint ins (k : seq nat) (w : N) (t : seq (seq nat * N)) : seq (seq nat * N) :=
  if t is kw :: t' then
    (if k == kw.1 then (kw.1, N.add w kw.2) :: t' else kw :: ins k w t')
  else [:: (k, w)].

Definition aggregate (l : seq (seq nat * N)) : seq (seq nat * N) :=
  foldr (fun kw t => ins kw.1 kw.2 t) [::] l.

Definition ptab (Xs x : seq nat) : seq (seq nat * N) :=
  aggregate [seq (omask (csol Xs x sw.1), sw.2) | sw <- c_bgw c].

Definition wq (t : seq (seq nat * N)) (W w : seq nat) : N :=
  sumN [seq kw.2 | kw <- t & agreel W kw.1 w].

Definition px_fast {F} (o : fops F) (pt : seq (seq nat * N)) (W w : seq nat) : F :=
  frat o (wq pt W w) (c_D c).

(* The tables of every do-set in ds, for all its values, computed once. *)
Definition pmemo (ds : seq (seq nat)) : seq (seq (seq (seq nat * N))) :=
  [seq [seq ptab Xs (upd_env (nseq (c_n c) 0) Xs xv) | xv <- assigns (ccards Xs)] | Xs <- ds].

Definition ptab_of (ds : seq (seq nat)) (pm : seq (seq (seq (seq nat * N)))) (Xs s : seq nat) :=
  if Xs \in ds then nth [::] (nth [::] pm (index Xs ds)) (mr (ccards Xs) (restr s Xs))
  else ptab Xs s.

(* ---------------------------------------------------------------------------- *)
(* Formulas (CORPUS.md 5.1, 5.3).                                               *)

(* The value of a formula at the environment s, with a flag that is true when a zero
   denominator was met (in an fP or an fDiv). fP Ys Zs Xs is P_x(y, z) / P_x(z) (SP08
   p. 1953). The direct definition. *)
Fixpoint feval {F} (o : fops F) (s : seq nat) (f : formula) : F * bool :=
  match f with
  | fOne => (fone o, false)
  | fP Ys Zs Xs =>
      let a := px_def o Xs s (Ys ++ Zs) s in
      let b := px_def o Xs s Zs s in (fdiv o a b, fis0 o b)
  | fMul f1 f2 =>
      let r1 := feval o s f1 in let r2 := feval o s f2 in
      (fmul o r1.1 r2.1, r1.2 || r2.2)
  | fDiv f1 f2 =>
      let r1 := feval o s f1 in let r2 := feval o s f2 in
      (fdiv o r1.1 r2.1, [|| r1.2, r2.2 | fis0 o r2.1])
  | fSum Vs f1 =>
      let rs := [seq feval o (upd_env s Vs vals) f1 | vals <- assigns (ccards Vs)] in
      (fsum o (unzip1 rs), has snd rs)
  end.

End Semantics.

(* A formula whose fP terms carry their tables of values, indexed by the values of their
   vertices. *)
Inductive cform (F : Type) : Type :=
| cOne : cform F
| cP : seq nat -> seq (F * bool) -> cform F
| cMul : cform F -> cform F -> cform F
| cDiv : cform F -> cform F -> cform F
| cSum : seq nat -> cform F -> cform F.
Arguments cOne {F}. Arguments cP {F}. Arguments cMul {F}. Arguments cDiv {F}.
Arguments cSum {F}.

Notation fp_key := (seq nat * seq nat * seq nat)%type.

Fixpoint fp_keys (f : formula) : seq fp_key :=
  match f with
  | fOne => [::]
  | fP Ys Zs Xs => [:: (Ys, Zs, Xs)]
  | fMul f1 f2 | fDiv f1 f2 => fp_keys f1 ++ fp_keys f2
  | fSum _ f1 => fp_keys f1
  end.

(* The vertices of f that no enclosing fSum binds (CORPUS.md 5.3, 5.4). *)
Fixpoint free_vs (f : formula) : seq nat :=
  match f with
  | fOne => [::]
  | fP Ys Zs Xs => Ys ++ Zs ++ Xs
  | fMul f1 f2 | fDiv f1 f2 => free_vs f1 ++ free_vs f2
  | fSum Vs f1 => [seq v <- free_vs f1 | v \notin Vs]
  end.

(* A value from a list of values computed for the keys ks, or computed now. *)
Definition lookup {K : eqType} {V : Type} (ks : seq K) (vs : seq V) (k : K) (d : V)
    (mk : K -> V) : V :=
  if k \in ks then nth d vs (index k ks) else mk k.

Section Compile.
Context {F : Type} (o : fops F) (c : cmodel).
Variables (ds : seq (seq nat)) (pm : seq (seq (seq (seq nat * N)))).

(* The value of fP Ys Zs Xs at the environment s, and whether its denominator is 0, from
   the tables of P_x (SP08 p. 1953: P_x(y, z) / P_x(z); the common denominator D of the
   two cancels). *)
Definition fp_entry (Ys Zs Xs s : seq nat) : F * bool :=
  let pt := ptab_of c ds pm Xs s in
  let b := wq pt Zs s in (frat o (wq pt (Ys ++ Zs) s) b, N.eqb b N0).

(* The table of fP Ys Zs Xs: its entries for all values of Ys ++ Zs ++ Xs. *)
Definition fp_table3 (Ys Zs Xs : seq nat) : seq (F * bool) :=
  [seq fp_entry Ys Zs Xs (upd_env (nseq (c_n c) 0) (Ys ++ Zs ++ Xs) vals)
  | vals <- assigns (ccards c (Ys ++ Zs ++ Xs))].

Definition fp_table (k : fp_key) : seq (F * bool) := fp_table3 k.1.1 k.1.2 k.2.

Fixpoint compile_with (ks : seq fp_key) (ts : seq (seq (F * bool))) (f : formula) : cform F :=
  match f with
  | fOne => cOne
  | fP Ys Zs Xs => cP (Ys ++ Zs ++ Xs) (lookup ks ts (Ys, Zs, Xs) [::] fp_table)
  | fMul f1 f2 => cMul (compile_with ks ts f1) (compile_with ks ts f2)
  | fDiv f1 f2 => cDiv (compile_with ks ts f1) (compile_with ks ts f2)
  | fSum Vs f1 => cSum Vs (compile_with ks ts f1)
  end.

Definition compile (f : formula) : cform F :=
  let ks := undup (fp_keys f) in compile_with ks (map fp_table ks) f.

(* The value of a compiled formula: [feval] with the fP values read from their tables. *)
Fixpoint ceval (s : seq nat) (f : cform F) : F * bool :=
  match f with
  | cOne => (fone o, false)
  | cP vs t => nth (fzero o, true) t (mr (ccards c vs) (restr s vs))
  | cMul f1 f2 =>
      let r1 := ceval s f1 in let r2 := ceval s f2 in (fmul o r1.1 r2.1, r1.2 || r2.2)
  | cDiv f1 f2 =>
      let r1 := ceval s f1 in let r2 := ceval s f2 in
      (fdiv o r1.1 r2.1, [|| r1.2, r2.2 | fis0 o r2.1])
  | cSum Vs f1 =>
      let rs := [seq ceval (upd_env s Vs vals) f1 | vals <- assigns (ccards c Vs)] in
      (fsum o (unzip1 rs), has snd rs)
  end.

End Compile.

(* ---------------------------------------------------------------------------- *)
(* Well-formedness of models and formulas, and the evaluation of a model.       *)

(* A set of observed vertices: strictly increasing, below n, not latent. *)
Definition obs_set (n : nat) (L s : seq nat) : bool :=
  sorted ltn s && all (fun v => (v < n) && (v \notin L)) s.
Definition disj (s t : seq nat) : bool := all (fun v => v \notin t) s.

(* CORPUS.md 5.1, 5.4: the sets of every fP are pairwise disjoint sets of observed
   vertices; the set of every fSum is a set of observed vertices. *)
Fixpoint formula_wf (n : nat) (L : seq nat) (f : formula) : bool :=
  match f with
  | fOne => true
  | fP Ys Zs Xs => [&& obs_set n L Ys, obs_set n L Zs, obs_set n L Xs, disj Ys Zs,
                       disj Ys Xs & disj Zs Xs]
  | fMul f1 f2 | fDiv f1 f2 => formula_wf n L f1 && formula_wf n L f2
  | fSum Vs f1 => obs_set n L Vs && formula_wf n L f1
  end.

(* A model (card, laws, tables) of the graph (n, es, L), CORPUS.md 5.2: n cardinalities,
   each >= 1; one law per latent vertex, in increasing order, of length card(l), with
   denominators >= 1, summing to exactly 1; one table per observed vertex, of the
   mixed-radix length over its parents, with entries < card(v). *)
Definition model_okb (g : graph) (m : model) : bool :=
  let: (n, es, L) := g in
  let: (card, laws, tables) := m in
  let obs := observed_vs n L in
  [&& size card == n, all (fun k => 0 < k) card, size laws == size L,
      all (fun l => law_ok (cv card l).+1 (nth [::] laws (index l L))) L,
      size tables == size obs &
      all (fun v => let t := nth [::] tables (index v obs) in
                    (size t == foldr muln 1 (cards card (parents n es v)))
                    && all (fun e => e < nth 1 card v) t) obs].

(* The free vertices of f outside X and Y, in increasing order (CORPUS.md 5.4). *)
Definition extra (n : nat) (X Y : seq nat) (f : formula) : seq nat :=
  [seq v <- iota 0 n | [&& v \in free_vs f, v \notin X & v \notin Y]].

(* One result per environment: the values of X, Y and the extra free vertices; the
   formula's value; P_x(y); whether a zero denominator was met; whether the two values
   are equal. *)
Notation result F := (seq nat * F * F * bool * bool)%type.

(* The model is positive: P(v) > 0 for every assignment v of the observed vertices
   (CORPUS.md 5.2). *)
Definition model_positive (c : cmodel) : bool :=
  let z := nseq (c_n c) 0 in
  let obs := observed_vs (c_n c) (c_L c) in
  let pt0 := ptab c [::] z in
  all (fun vals => N.ltb N0 (wq pt0 obs (upd_env z obs vals))) (assigns (ccards c obs)).

(* The do-sets of a case: X and the sets Xs of the fP terms of f. *)
Definition dsof (X : seq nat) (f : formula) : seq (seq nat) :=
  undup (X :: [seq k.2 | k <- fp_keys f]).

(* All values of X and Y. *)
Definition xys (c : cmodel) (X Y : seq nat) : seq (seq nat * seq nat) :=
  [seq (xv, yv) | xv <- assigns (ccards c X), yv <- assigns (ccards c Y)].

(* The environment (x, y, w) (CORPUS.md 5.4, as amended for R8). *)
Definition env_of (c : cmodel) (X Y E : seq nat) (xy : seq nat * seq nat) (ev : seq nat) :=
  upd_env (upd_env (upd_env (nseq (c_n c) 0) X xy.1) Y xy.2) E ev.

(* The result at one environment. *)
Definition result_at {F} (o : fops F) (c : cmodel) ds pm (cf : cform F) (X Y E : seq nat)
    (xy : seq nat * seq nat) (ev : seq nat) : result F :=
  let s := env_of c X Y E xy ev in
  let r := ceval o c s cf in
  let t := px_fast c o (ptab_of c ds pm X s) Y s in
  (xy.1 ++ xy.2 ++ ev, r.1, t, r.2, feq o r.1 t).

Definition results_with {F} (o : fops F) (c : cmodel) (X Y E : seq nat) ds pm (cf : cform F) :=
  [seq result_at o c ds pm cf X Y E xy ev | xy <- xys c X Y, ev <- assigns (ccards c E)].

(* The evaluation of a formula case (X, Y, f) in a model of g: whether the model is
   positive, and the results at all values x of X, y of Y and w of the extra free
   vertices. *)
Definition model_eval {F} (o : fops F) (g : graph) (X Y : seq nat) (f : formula) (m : model)
    : bool * seq (result F) :=
  let c := cm_of g m in
  let ds := dsof X f in
  let pm := pmemo c ds in
  (model_positive c, results_with o c X Y (extra (c_n c) X Y f) ds pm (compile o c ds pm f)).
