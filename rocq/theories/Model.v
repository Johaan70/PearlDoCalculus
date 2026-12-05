(* Phase V, unit V5, R3: SP08's probabilistic causal model on a graph, the solution of
   its equations, the probability of an event, marginals and conditionals, and the
   submodel M_x of an intervention do(x).
   Sources: rocq/SOURCES.md, sections R3.1-R3.6 and R3.9; readings in
   rocq/DEFINITIONS.md (9-16 and 40-46). *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq path choice.
From mathcomp Require Import fintype fingraph finfun finset bigop ssralg ssrnum.
From PearlRocq Require Import Graph DepFun.

Unset Printing Implicit Defensive.

(* ---------------------------------------------------------------------------- *)
(* Facts about acyclic graphs used by the recursion along the graph.             *)

Section GraphFacts.
Context {n : nat}.
Implicit Types (G : graph n).

Lemma in_pa G v w : (w \in pa G v) = edge G w v.
Proof. by rewrite inE. Qed.

Lemma an_refl G v : v \in an G v.
Proof. by rewrite in_an; exact: connect0. Qed.

(* In an acyclic graph, the head of an edge is not an ancestor of its tail. *)
Lemma no_cycle {G v w} : acyclic G -> edge G w v -> ~~ ancestor G v w.
Proof.
move=> AG wv; apply/negP => /ancestorP [vw | [p /and4P [_ P U /eqP L]]].
  by subst w; move: (acyclic_irrefl AG v); rewrite wv.
by move/negP: (AG v p); apply; rewrite P U L wv.
Qed.

Lemma an_parent_sub {G v w x} : w \in pa G v -> x \in an G w -> x \in an G v.
Proof. by rewrite in_pa !in_an => wv xw; exact: connect_trans xw (connect1 wv). Qed.

(* A parent has strictly fewer ancestors: the measure of the recursion. *)
Lemma an_parent_lt {G v w} : acyclic G -> w \in pa G v -> (#|an G w| < #|an G v|)%N.
Proof.
move=> AG wpa; apply: proper_card; apply/properP; split.
  by apply/subsetP => x; exact: an_parent_sub wpa.
exists v; first exact: an_refl.
by rewrite in_an; apply: (no_cycle AG); rewrite -in_pa.
Qed.

Lemma card_an_le G v : (#|an G v| <= n)%N.
Proof. exact: leq_trans (max_card _) (eq_leq (card_ord n)). Qed.

(* Latent vertices without parents (reading 12): they are SP08's shared background
   variables U (DEFINITIONS.md, "Hidden-variable DAG"). RERS p. 344 allows latent
   vertices with parents; R3 does not need the condition, R4 states it of its graphs. *)
Definition latent_exogenous G : bool := [forall l in latent G, pa G l == set0].

End GraphFacts.

(* An element of a nonempty finite type. *)
Definition default_of {T : finType} (H : (0 < #|T|)%N) : T.
Proof. by case/card_gt0P/sigW: H. Qed.

Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(* ---------------------------------------------------------------------------- *)
(* The model.                                                                   *)

(* A probabilistic causal model on the graph G, with probabilities in R.
   SP08 Def. 1, p. 1943: "A probabilistic causal model (PCM) is a tuple
   M = ⟨U, V, F, P(u)⟩ [...] F is a set of functions {f_1, ..., f_n} such that each f_i
   is a mapping from a subset of U ∪ V \ {V_i} to V_i"; SP08 p. 1944: "P(u) =
   ∏_{u_i∈u} P(u_i)"; Pearl09 p. 107, eq. (5): "U_Z, U_X and U_Y are assumed to be
   jointly independent but, otherwise, arbitrarily distributed".
   * [value v]: the finite, nonempty value set of the vertex v (reading 40);
   * [bg v], [bg_law v]: the background variable of v, with its own law (a function into
     R, non-negative, summing to 1); the backgrounds are independent (P(u) below);
   * [mech v a e]: the function f_v, applied to the values a of the vertices and to the
     background value e of v; [mech_local]: f_v depends on a only through the parents
     of v in G (SP08 p. 1944: "Any two variables V_i ∈ U ∪ V, V_j ∈ V such that V_i
     appears in the description of f_j are connected by a directed arrow from V_i to
     V_j"; reading 10).
   Latent vertices are vertices of G like the others; with no parents
   ([latent_exogenous]) the value of a latent vertex is a function of its own
   background only, and the latent vertices are SP08's shared background variables U
   (readings 11, 12, 40). *)
Record pcm (R : numFieldType) (n : nat) (G : graph n) := PCM {
  value : 'I_n -> finType;
  value_inhabited : forall v, (0 < #|value v|)%N;
  bg : 'I_n -> finType;
  bg_law : forall v, bg v -> R;
  bg_law_ge0 : forall v e, 0 <= bg_law v e;
  bg_law_sum1 : forall v, \sum_(e : bg v) bg_law v e = 1;
  mech : forall v, {dffun forall w : 'I_n, value w} -> bg v -> value v;
  mech_local : forall v (a b : {dffun forall w : 'I_n, value w}) e,
    (forall w, w \in pa G v -> a w = b w) -> mech v a e = mech v b e
}.
Arguments pcm R {n} G.
Arguments PCM {R n G}.
Arguments value {R n G}.
Arguments value_inhabited {R n G}.
Arguments bg {R n G}.
Arguments bg_law {R n G}.
Arguments bg_law_ge0 {R n G}.
Arguments bg_law_sum1 {R n G}.
Arguments mech {R n G}.
Arguments mech_local {R n G}.

(* An assignment of values to all vertices (a value of V ∪ L), and an assignment of
   values to all background variables (a value u of SP08's U). A value assignment to a
   set W of vertices is represented by an assignment of all vertices, of which only the
   values on W are read (reading 41). *)
Notation assignment M := {dffun forall v : ordinal _, value M v}.
Notation background M := {dffun forall v : ordinal _, bg M v}.

Section Model.
Context {R : numFieldType} {n : nat} {G : graph n}.
Implicit Types (M : pcm R G) (W X Y Z : {set 'I_n}).

(* P(u) = ∏_{u_i∈u} P(u_i): SP08 p. 1944. *)
Definition Pu M (u : background M) : R := \prod_v bg_law M v (u v).

(* The solution of the equations of M for the background value u: SP08 Def. 1,
   p. 1943, "⋃F is a function from U to V"; SP08 p. 1944, "all induced graphs must be
   acyclic". Computed by n rounds of the equations from an arbitrary start; in an
   acyclic graph the result is the unique solution ([sol_eq], [sol_unique]; reading
   42). *)
Definition default_assignment M : assignment M :=
  finfun (fun v => default_of (value_inhabited M v)).

Definition step M (u : background M) (a : assignment M) : assignment M :=
  finfun (fun v => mech M v a (u v)).

Definition sol M (u : background M) : assignment M :=
  iter n (step M u) (default_assignment M).

(* The probability of the event "the vertices of W take the values w":
   SP08 p. 1944, "P(γ) = ∑_{u | u ⊨ γ} P(u), where u ⊨ γ is taken to mean that each
   variable assignment in γ holds true in the corresponding submodel of M when the
   exogenous variables U assume values u" (reading 13). As a function of w it is the
   marginal law of the vertices in W ([prob_marginal]). *)
Definition prob M W (w : assignment M) : R :=
  \sum_(u : background M | agree W (sol M u) w) Pu M u.

(* The joint law of all the vertices, P(v_1, ..., v_n) (Pearl09 eq. (15)). *)
Definition joint M (a : assignment M) : R := prob M setT a.

(* The observed law P(v) over the observed vertices V (SP08 p. 1944: "induces a
   distribution P(v) over the observable domain"). *)
Definition observed_law M (a : assignment M) : R := prob M (observed G) a.

(* The conditional probability P(y | z) = P(y, z) / P(z): SP08 p. 1953 ("defined to be
   equal to P(y, z|do(x))/P(z|do(x))"), SP06 p. 3; Y and Z are read off the same
   assignment a. Division by 0 gives 0 (reading 15). *)
Definition cond M Y Z (a : assignment M) : R := prob M (Y :|: Z) a / prob M Z a.

(* The kernel of the vertex v: the probability that the mechanism f_v, fed with the
   values a of the parents of v and with its background variable, outputs a v.
   Pearl09 p. 110, eq. (15): the factor P(v_i | pa_i); RERS p. 364, eq. (29),
   "the kernel"; reading 16. *)
Definition kernel M v (a : assignment M) : R :=
  \sum_(e : bg M v | mech M v a e == a v) bg_law M v e.

(* The submodel M_x of the intervention do(X = x): SP06 p. 3, "M_x = ⟨U, V, F_x, P(U)⟩,
   where F_x, is obtained by replacing f_X ∈ F for every X ∈ X with a new function that
   outputs a constant value x given by do(x)"; Pearl09 pp. 107-108: "replacing them by
   a constant X = x, while keeping the rest of the model unchanged" (reading 14). The
   values of x outside X are not read. *)
Definition do_mech M X (x : assignment M) v (a : assignment M) (e : bg M v) : value M v :=
  if v \in X then x v else mech M v a e.

Lemma do_mech_local M X (x : assignment M) v (a b : assignment M) e :
  (forall w, w \in pa G v -> a w = b w) -> do_mech M X x v a e = do_mech M X x v b e.
Proof. by move=> H; rewrite /do_mech (mech_local M v a b e H). Qed.

Definition submodel M X (x : assignment M) : pcm R G :=
  PCM (value M) (value_inhabited M) (bg M) (bg_law M) (bg_law_ge0 M) (bg_law_sum1 M)
    (do_mech M X x) (do_mech_local M X x).

(* The interventional distribution: Pearl09 eq. (7), p. 108, "P_M(y|do(x)) ≜
   P_{M_x}(y)"; SP08 p. 1944, "P(y|do(x)) or P_x(y)". *)
Definition Pdo M X (x : assignment M) Y (y : assignment M) : R :=
  prob (submodel M X x) Y y.

(* The conditional interventional distribution P(y|do(x), z) = P_x(y, z) / P_x(z):
   SP08 p. 1953, SP06 p. 3 (reading 15). *)
Definition Pdo_cond M X (x : assignment M) Y Z (a : assignment M) : R :=
  cond (submodel M X x) Y Z a.

(* ---------------------------------------------------------------------------- *)
(* The solution.                                                                *)

Lemma stepE M u (a : assignment M) v : step M u a v = mech M v a (u v).
Proof. by rewrite /step ffunE. Qed.

Lemma mech_submodel M X (x : assignment M) v (a : assignment M) e :
  mech (submodel M X x) v a e = if v \in X then x v else mech M v a e.
Proof. by []. Qed.

(* Two solutions, for background values that agree on the ancestors of v, agree at v. *)
Lemma solves_local {M} {a b : assignment M} {u u' : background M} {v} :
  acyclic G ->
  (forall w, a w = mech M w a (u w)) -> (forall w, b w = mech M w b (u' w)) ->
  (forall w, w \in an G v -> u w = u' w) -> a v = b v.
Proof.
move=> AG Ha Hb; have [k] := ubnP #|an G v|; elim: k v => // k IH v.
rewrite ltnS => lt_vk Huu.
rewrite Ha Hb (Huu v (an_refl G v)).
apply: mech_local => w wpa; apply: IH.
  exact: leq_trans (an_parent_lt AG wpa) lt_vk.
by move=> x xw; apply: Huu; exact: an_parent_sub wpa xw.
Qed.

(* [sol M u] solves the equations of M (SP08 Def. 1). *)
Theorem sol_eq M u v : acyclic G -> sol M u v = mech M v (sol M u) (u v).
Proof.
move=> AG.
have fix_k k : forall w, (#|an G w| <= k)%N ->
    iter k (step M u) (default_assignment M) w
    = iter k.+1 (step M u) (default_assignment M) w.
  elim: k => [|k IH] w le_wk.
    have h : (0 < #|an G w|)%N.
      by apply/card_gt0P; exists w; exact: an_refl.
    by rewrite ltnNge le_wk in h.
  rewrite iterS iterS !stepE.
  apply: mech_local => p ppa; apply: IH.
  by rewrite -ltnS; exact: leq_trans (an_parent_lt AG ppa) le_wk.
by rewrite /sol (fix_k n v (card_an_le G v)) iterS stepE.
Qed.

(* ... and it is the only solution. *)
Theorem sol_unique {M} {u : background M} {a : assignment M} : acyclic G ->
  (forall v, a v = mech M v a (u v)) -> a = sol M u.
Proof.
move=> AG Ha; apply/ffunP => v.
by apply: (solves_local AG Ha (fun w => sol_eq M u w AG)).
Qed.

(* The value of the solution at v depends only on the background values of the
   ancestors of v. *)
Theorem sol_local M (u u' : background M) v : acyclic G ->
  (forall w, w \in an G v -> u w = u' w) -> sol M u v = sol M u' v.
Proof.
by move=> AG; exact: solves_local AG (fun w => sol_eq M u w AG) (fun w => sol_eq M u' w AG).
Qed.

(* A latent vertex without parents is a background variable: its mechanism reads only
   its own background value (reading 12). *)
Lemma latent_background M l (a b : assignment M) e :
  latent_exogenous G -> l \in latent G -> mech M l a e = mech M l b e.
Proof.
move=> /forall_inP LE lL; apply: mech_local => w.
by rewrite (eqP (LE l lL)) inE.
Qed.

(* ---------------------------------------------------------------------------- *)
(* Laws, marginals.                                                             *)

Lemma Pu_ge0 M u : 0 <= Pu M u.
Proof. by rewrite /Pu; apply: prodr_ge0 => v _; exact: bg_law_ge0. Qed.

Theorem Pu_sum1 M : \sum_(u : background M) Pu M u = 1.
Proof.
rewrite /Pu sum_dffun_prod; apply: big1 => v _; exact: bg_law_sum1.
Qed.

Lemma prob_ge0 M W (w : assignment M) : 0 <= prob M W w.
Proof. by rewrite /prob; apply: sumr_ge0 => u _; exact: Pu_ge0. Qed.

Lemma joint_ge0 M (a : assignment M) : 0 <= joint M a.
Proof. exact: prob_ge0. Qed.

(* P(γ) depends only on the values of w on W. *)
Lemma prob_agree M W (w w' : assignment M) : agree W w w' -> prob M W w = prob M W w'.
Proof. by move=> ww'; rewrite /prob; apply: eq_bigl => u; exact: agree_eqr ww'. Qed.

(* The empty event has probability 1. *)
Theorem prob_set0 M (w : assignment M) : prob M set0 w = 1.
Proof. by rewrite /prob -(Pu_sum1 M); apply: eq_bigl => u; exact: agree0. Qed.

Lemma joint_sol M (a : assignment M) : joint M a = \sum_(u | sol M u == a) Pu M u.
Proof. by rewrite /joint /prob; apply: eq_bigl => u; exact: agree_setT. Qed.

(* The probability of W = w is the marginal of the joint law: the sum of P(a) over the
   assignments a of all vertices that agree with w on W. *)
Theorem prob_marginal M W (w : assignment M) :
  prob M W w = \sum_(a : assignment M | agree W a w) joint M a.
Proof.
rewrite /prob (partition_big (sol M) (fun a => agree W a w)) //.
apply: eq_bigr => a Ha; rewrite joint_sol; apply: eq_bigl => u.
by case: eqP => [-> | _]; rewrite ?Ha ?andbF.
Qed.

(* The joint law sums to 1. *)
Theorem joint_sum1 M : \sum_(a : assignment M) joint M a = 1.
Proof.
rewrite -(prob_set0 M (default_assignment M)) prob_marginal.
by apply: eq_bigl => a; rewrite agree0.
Qed.

(* A marginal of a marginal is the smaller marginal: for W' ⊆ W, summing the marginal
   law on W over the values of the vertices of W \ W' (the other values fixed by a)
   gives the marginal law on W'. *)
Theorem prob_marginal_sub M W W' (a : assignment M) : W' \subset W ->
  \sum_(b : assignment M | agree (~: (W :\: W')) b a) prob M W b = prob M W' a.
Proof.
move=> sub.
have E : ~: (W :\: W') :&: W = W'.
  apply/setP => v; rewrite !inE; case vW': (v \in W') => /=.
    exact: (subsetP sub v vW').
  exact: andNb.
have U : ~: (W :\: W') :|: W = setT.
  by apply/setP => v; rewrite !inE; case: (v \in W); case: (v \in W').
rewrite /prob (exchange_big_dep xpredT) // [RHS]big_mkcond; apply: eq_bigr => u _.
by rewrite sum_merge // E.
Qed.

(* ---------------------------------------------------------------------------- *)
(* The submodel.                                                                *)

Lemma sol_submodel0 M (x : assignment M) (u : background M) :
  sol (submodel M set0 x) u = sol M u.
Proof.
rewrite /sol; apply: eq_iter => a; apply/ffunP => v.
rewrite [LHS]stepE [RHS]stepE mech_submodel.
by case: ifP => //; rewrite in_set0.
Qed.

(* do(∅) changes nothing. *)
Theorem prob_submodel0 M (x : assignment M) W (w : assignment M) :
  prob (submodel M set0 x) W w = prob M W w.
Proof. by rewrite /prob; apply: eq_bigl => u; rewrite sol_submodel0. Qed.

Lemma sol_submodel_in M X (x : assignment M) u v :
  v \in X -> sol (submodel M X x) u v = x v.
Proof.
move=> vX; have n0 : (0 < n)%N := leq_ltn_trans (leq0n v) (ltn_ord v).
by rewrite /sol (iter_predS _ _ _ n0) stepE mech_submodel vX.
Qed.

(* Under do(X = x), X = x has probability 1. *)
Theorem prob_submodel_in M X (x : assignment M) : prob (submodel M X x) X x = 1.
Proof.
rewrite /prob -(Pu_sum1 M); apply: eq_bigl => u.
by apply/forall_inP => v vX; rewrite sol_submodel_in ?eqxx.
Qed.

End Model.
