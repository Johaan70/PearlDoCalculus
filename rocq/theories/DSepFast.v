(* Phase V, unit V5, R7: a fast d-separation check, proved to decide R2's [dsep]
   (theorem [dsepfP]) and to equal R2's check [dsepb] (theorem [dsepf_dsepb]); and a
   computable acyclicity check (theorem [acyclicbP]).

   R2's [dsepb] enumerates every list of steps of fewer than n steps, which is out of
   reach for graphs of 7 to 12 vertices. The fast check searches walks instead of paths:
   a walk may repeat vertices, and its interior nodes are open when a collider is an
   ancestor of the conditioning set and a non-collider is not in it. The states of the
   search are pairs (h, v): the walk has reached v, by an edge with an arrowhead at v
   when h is true. The key lemma, [shorten_top], turns an open walk between two distinct
   vertices into an open path (Pearl09 Def. 1, p. 106, is stated on paths): a repeated
   vertex is cut out, and the node that the cut creates is open (DEFINITIONS.md,
   reading 60). *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq path.
From mathcomp Require Import fintype fingraph finset.
From PearlRocq Require Import Graph DSep DSepCheck Reach.

Unset Printing Implicit Defensive.

(* An interior node is open given Dp and Sp when, as a collider, its vertex is in Dp
   (the ancestors of the conditioning set), and, as a non-collider, its vertex is not in
   Sp (the conditioning set). Pearl09 Def. 1, p. 106, negated: neither "an
   arrow-emitting node that is in S" nor "a collision node that is outside S and has no
   descendant in S" (lemma [op_blocks]). *)
Definition op {n : nat} (Dp Sp : pred 'I_n) (t : node n) : bool :=
  if collider t then Dp (node_vertex t) else ~~ Sp (node_vertex t).
Arguments op {n} Dp Sp t : simpl never.

Lemma op_ext {n} (Dp Dp' Sp Sp' : pred 'I_n) t :
  Dp =1 Dp' -> Sp =1 Sp' -> op Dp Sp t = op Dp' Sp' t.
Proof. by move=> ED ES; rewrite /op ED ES. Qed.

Section Open.
Context {n : nat} (Dp Sp : pred 'I_n).

(* [ow h u p]: every node of the walk p from u is open, the node at u included, where
   the walk arrived at u by an edge with an arrowhead at u when h is true. *)
Fixpoint ow (h : bool) (u : 'I_n) (p : seq (bool * 'I_n)) : bool :=
  if p is (d, v) :: p' then op Dp Sp (Node h u (~~ d)) && ow d v p' else true.

(* Every interior node of the walk p is open. *)
Definition topen (p : seq (bool * 'I_n)) : bool :=
  if p is (d, v) :: p' then ow d v p' else true.

Lemma ow_cat h u p q :
  ow h u (p ++ q) = ow h u p && ow (last h (map fst p)) (last u (map snd p)) q.
Proof. by elim: p h u => [|[d v] p IH] h u //=; rewrite IH andbA. Qed.

Lemma ow_interior h u p : ow h u p = all (op Dp Sp) (interior ((h, u) :: p)).
Proof. by elim: p h u => [|[d v] p IH] h u //=; rewrite IH. Qed.

Lemma topenE p : all (op Dp Sp) (interior p) = topen p.
Proof. by case: p => [|[d v] p] //; exact: (esym (ow_interior d v p)). Qed.

Lemma ow_topen h u p : ow h u p -> topen p.
Proof. by case: p => [|[d v] p] //= /andP[]. Qed.

Lemma topen_suffix p1 p2 : p1 != [::] -> topen (p1 ++ p2) -> topen p2.
Proof.
case: p1 => [|[d v] r] // _; change (ow d v (r ++ p2) -> topen p2).
rewrite ow_cat => /andP[_]; exact: ow_topen.
Qed.

End Open.

Lemma steps_ok_cat {n} (G : graph n) u p q :
  steps_ok G u (p ++ q) = steps_ok G u p && steps_ok G (last u (map snd p)) q.
Proof. by elim: p u => [|[d v] p IH] u //=; rewrite IH andbA. Qed.

(* A vertex x on a walk: the walk is cut after its first visit of x. *)
Lemma split_at {n} (x : 'I_n) (p : seq (bool * 'I_n)) :
  x \in map snd p -> exists e p1 p2, p = rcons p1 (e, x) ++ p2.
Proof.
case/mapP=> [[e y] ep /= ->].
case/splitPr: ep => p1 p2.
by exists e, p1, p2; rewrite cat_rcons.
Qed.

Section Walks.
Context {n : nat} {G : graph n} {Dp Sp : pred 'I_n}.
(* An ancestor of an element of Dp is in Dp (true of the ancestors of a set). *)
Hypothesis Dup : forall u v, edge G u v -> Dp v -> Dp u.

(* A walk that leaves u forward and ends with a backward step, all of whose nodes are
   open, has a collider that is a descendant of u: u is in Dp. *)
Lemma descend p u v :
  steps_ok G u ((true, v) :: p) -> ow Dp Sp true v p -> ~~ last true (map fst p) -> Dp u.
Proof.
elim: p u v => [|[d2 w] p IH] u v /=.
  by move=> _ _.
case/andP=> uv W /andP[O O'] L.
suff Dv : Dp v by exact: (Dup u v uv Dv).
case: d2 W O O' L => W O O' L.
  exact: (IH v w W O' L).
by move: O; rewrite /op /=.
Qed.

(* Cutting the closed walk rcons p1 (e, x) out of a walk that visits x twice: the node
   that the cut creates at x is open. *)
Lemma junction h x p1 e d' :
  steps_ok G x (rcons p1 (e, x)) -> ow Dp Sp h x (rcons p1 (e, x)) ->
  op Dp Sp (Node e x (~~ d')) -> op Dp Sp (Node h x (~~ d')).
Proof.
have Le : last true (map fst (rcons p1 (e, x))) = e by rewrite map_rcons last_rcons.
case E: (rcons p1 (e, x)) Le => [|[d v] rest]; first by case: p1 E.
move=> Le W /andP[O1 O] O2; clear E.
move: W O Le O1 O2; rewrite /op; case: h d' e d => [] [] [] [] //=.
move=> W O Le _ _; apply: (descend rest x v W O).
by rewrite Le.
Qed.

Lemma ow_join h x p1 e p2 :
  steps_ok G x (rcons p1 (e, x)) -> ow Dp Sp h x (rcons p1 (e, x)) -> ow Dp Sp e x p2 ->
  ow Dp Sp h x p2.
Proof.
case: p2 => [|[d' v'] p2] // W1 O1 /andP[Oj O2].
apply/andP; split; last exact: O2.
exact: (junction _ _ _ _ _ W1 O1 Oj).
Qed.

(* A walk from x, entered with arrowhead h, shortens to one without repeated vertices,
   with the same last vertex and its vertices among those of the walk. *)
Lemma shorten_ctx k h x p : size p < k -> steps_ok G x p -> ow Dp Sp h x p ->
  exists q, [/\ steps_ok G x q, ow Dp Sp h x q, uniq (x :: map snd q),
              last x (map snd q) = last x (map snd p) & {subset map snd q <= map snd p}].
Proof.
elim: k h x p => [|k IH] h x p; first by rewrite ltn0.
move=> sz W O.
have [xin | xnin] := boolP (x \in map snd p).
  have [e [p1 [p2 E]]] := split_at x p xin; subst p.
  move: W O; rewrite steps_ok_cat ow_cat !map_rcons !last_rcons /=.
  move=> /andP[W1 W2] /andP[O1 O2].
  have O3 : ow Dp Sp h x p2 := ow_join _ _ _ _ _ W1 O1 O2.
  have sz2 : size p2 < k.
    move: sz; rewrite size_cat size_rcons addSn ltnS => sz.
    exact: leq_ltn_trans (leq_addl _ _) sz.
  have [q [Wq Oq Uq Lq Sq]] := IH h x p2 sz2 W2 O3.
  exists q; split => //.
    by rewrite Lq map_cat last_cat map_rcons last_rcons.
  by move=> z /Sq zp; rewrite map_cat mem_cat zp orbT.
case: p sz W O xnin => [|[d v] p'] sz W O xnin.
  exists [::]; split; [by [] | by [] | by rewrite /= ?andbT ?in_nil | by [] | by move=> z].
case/andP: W => Wd W'; case/andP: O => Od O'.
have sz' : size p' < k by move: sz; rewrite ltnS.
have [q [Wq Oq Uq Lq Sq]] := IH d v p' sz' W' O'.
have Mq : map snd ((d, v) :: q) = v :: map snd q by [].
have Mp : map snd ((d, v) :: p') = v :: map snd p' by [].
exists ((d, v) :: q); rewrite Mq Mp; split.
- by apply/andP; split.
- by apply/andP; split.
- rewrite cons_uniq Uq andbT; move: xnin; rewrite Mp; apply: contra.
  by rewrite !in_cons; case/orP=> [-> // | /Sq ->]; rewrite orbT.
- exact: Lq.
- by move=> z; rewrite !in_cons => /orP[-> // | /Sq ->]; rewrite orbT.
Qed.

(* The key lemma: an open walk from x to y <> x shortens to an open path (Pearl09
   p. 105, SP08 p. 1945: a path has distinct vertices). *)
Theorem shorten_top k x y p : size p < k -> steps_ok G x p -> topen Dp Sp p ->
  last x (map snd p) = y -> x != y -> exists q, simple_path G x y q && topen Dp Sp q.
Proof.
elim: k p => [|k IH] p; first by rewrite ltn0.
move=> sz W O L xy.
have [xin | xnin] := boolP (x \in map snd p).
  have [e [p1 [p2 E]]] := split_at x p xin; subst p.
  apply: (IH p2 _ _ _ _ xy).
  - move: sz; rewrite size_cat size_rcons addSn ltnS => sz.
    exact: leq_ltn_trans (leq_addl _ _) sz.
  - by move: W; rewrite steps_ok_cat map_rcons last_rcons => /andP[_].
  - by apply: (topen_suffix _ _ _ _ _ O); rewrite -size_eq0 size_rcons.
  - by move: L; rewrite map_cat last_cat map_rcons last_rcons.
case: p sz W O L xnin => [|[d v] p'] sz W O L xnin.
  by have Lx : x = y := L; move: xy; rewrite -Lx eqxx.
case/andP: W => Wd W'.
have O' : ow Dp Sp d v p' := O.
have [q [Wq Oq Uq Lq Sq]] := shorten_ctx _ _ _ _ (ltnSn (size p')) W' O'.
have Mq : map snd ((d, v) :: q) = v :: map snd q by [].
have Mp : map snd ((d, v) :: p') = v :: map snd p' by [].
have T : topen Dp Sp ((d, v) :: q) := Oq.
exists ((d, v) :: q); rewrite T andbT /simple_path.
apply/and4P; split.
- by [].
- by apply/andP; split.
- rewrite Mq cons_uniq Uq andbT; move: xnin; rewrite Mp; apply: contra.
  by rewrite !in_cons; case/orP=> [-> // | /Sq ->]; rewrite orbT.
- by apply/eqP; rewrite -L; exact: Lq.
Qed.

End Walks.

(* The relation of the search: from state (h, u) to state (d, v) along the edge of the
   step (d, v), when the node at u is open. *)
Definition bb {n : nat} (G : graph n) (Dp Sp : pred 'I_n) : rel (bool * 'I_n) :=
  fun s t => (if t.1 then edge G s.2 t.2 else edge G t.2 s.2) && op Dp Sp (Node s.1 s.2 (~~ t.1)).
Arguments bb {n} G Dp Sp s t : simpl never.

Lemma path_bb {n} (G : graph n) Dp Sp h u p :
  path (bb G Dp Sp) (h, u) p = steps_ok G u p && ow Dp Sp h u p.
Proof. by elim: p h u => [|[d v] p IH] h u //=; rewrite IH /bb /= andbACA. Qed.

Section Check.
Context {n : nat}.
Implicit Types (G : graph n) (xs ys ss Dl : seq 'I_n).

(* The ancestors of the vertices of ss (reflexive; Graph.v [ancestor]). *)
Definition anc_of G ss : seq 'I_n := reach_to (verts n) (edge G) ss.

Lemma anc_ofP G ss v : (v \in anc_of G ss) = has (ancestor G v) ss.
Proof.
by apply/(reach_toP (verts n) (edge G) mem_verts ss v)/hasP => -[z zs avz]; exists z.
Qed.

Lemma anc_up G ss u v : edge G u v -> v \in anc_of G ss -> u \in anc_of G ss.
Proof.
move=> e; rewrite !anc_ofP => /hasP[z zs vz]; apply/hasP; exists z => //.
exact: connect_trans (connect1 e) vz.
Qed.

Lemma de_meet G ss v : (de G v :&: [set s in ss] != set0) = has (ancestor G v) ss.
Proof.
apply/set0Pn/hasP => [[z] | [z zs avz]].
  by rewrite in_setI in_de inE => /andP[avz zs]; exists z.
by exists z; rewrite in_setI in_de inE avz zs.
Qed.

(* Openness is the negation of Pearl09's two blocking clauses, node by node: first for
   any Dp containing Sp, with Dn the complement of Dp ("no descendant in S"), ... *)
Lemma op_gen (Dp Sp Dn : pred 'I_n) t :
  (forall v, Sp v -> Dp v) -> (forall v, Dn v = ~~ Dp v) ->
  op Dp Sp t = ~~ (~~ collider t && Sp (node_vertex t))
               && ~~ [&& collider t, ~~ Sp (node_vertex t) & Dn (node_vertex t)].
Proof.
move=> SD DnE; rewrite /op DnE; case: (collider t) => /=; last by rewrite andbT.
by case E: (Sp (node_vertex t)) => /=; [rewrite (SD _ E) | rewrite negbK].
Qed.

(* ... then for Pearl09's sets: Dp the vertices with a descendant in S. *)
Lemma op_blocks G (Sset : {set 'I_n}) t :
  op (fun v => de G v :&: Sset != set0) (fun v => v \in Sset) t =
  ~~ (~~ collider t && (node_vertex t \in Sset))
  && ~~ [&& collider t, node_vertex t \notin Sset & de G (node_vertex t) :&: Sset == set0].
Proof.
rewrite (op_gen _ _ (fun v => de G v :&: Sset == set0)) //.
- move=> v vS; have vS' : v \in Sset := vS.
  apply/set0Pn; exists v; rewrite in_setI in_de vS' andbT; exact: connect0.
- by move=> v; exact: (esym (negbK _)).
Qed.

Lemma op_anc G ss t :
  op (fun v => v \in anc_of G ss) (fun v => v \in ss) t =
  op (fun v => de G v :&: [set s in ss] != set0) (fun v => v \in [set s in ss]) t.
Proof.
apply: op_ext => v; first exact: (etrans (anc_ofP G ss v) (esym (de_meet G ss v))).
exact: (esym (in_set _ v)).
Qed.

(* A walk is open (every interior node) exactly when Pearl09's S does not block it. *)
Lemma topen_blocks G ss p :
  topen (fun v => v \in anc_of G ss) (fun v => v \in ss) p = ~~ blocks G [set s in ss] p.
Proof.
rewrite -topenE /blocks negb_or -!all_predC -all_predI.
apply: eq_all => t; rewrite op_anc.
exact: op_blocks.
Qed.

(* The first step (d, v) of a walk from x is an edge. *)
Definition first_ok G (x : 'I_n) (s : bool * 'I_n) : bool :=
  if s.1 then edge G x s.2 else edge G s.2 x.

(* The states at a vertex of ys other than x. *)
Definition goal_states ys (x : 'I_n) : seq (bool * 'I_n) :=
  [seq s <- steps n | (s.2 \in ys) && (s.2 != x)].

(* No first step from x leads to a state of Rx. *)
Definition from_ok G (x : 'I_n) (Rx : seq (bool * 'I_n)) : bool :=
  all (fun s => ~~ first_ok G x s || (s \notin Rx)) (steps n).

(* The states from which R reaches ys are computed once (Rall); for x in ys (never when
   the sets are disjoint, as [dsepf] requires) the goal excludes x itself. *)
Definition dsep_core G (R : rel (bool * 'I_n)) xs ys (Rall : seq (bool * 'I_n)) : bool :=
  all (fun x => from_ok G x (if x \in ys then reach_to (steps n) R (goal_states ys x)
                             else Rall)) xs.

Definition dsep_rel G (R : rel (bool * 'I_n)) xs ys : bool :=
  dsep_core G R xs ys (reach_to (steps n) R [seq s <- steps n | s.2 \in ys]).

Definition bbl G Dl ss : rel (bool * 'I_n) := bb G (fun v => v \in Dl) (fun v => v \in ss).

(* The fast check: X, Y, Z are pairwise disjoint and X and Y are d-separated by Z
   (Pearl09 Def. 1, p. 106; SP08 Def. 4, p. 1945; reading 8). The ancestors of ss are
   computed once, as an argument. *)
Definition dsepf G xs ys ss : bool :=
  disjoint3b xs ys ss && dsep_rel G (bbl G (anc_of G ss) ss) xs ys.

Lemma from_okP G x Rx : reflect (forall s, first_ok G x s -> s \notin Rx) (from_ok G x Rx).
Proof.
apply: (iffP allP) => [H s fo | H s _].
  by case/orP: (H s (mem_steps n s)) => //; rewrite fo.
apply/orP; case fo: (first_ok G x s); [right; exact: H s fo | by left].
Qed.

Lemma mem_goal ys x : x \notin ys ->
  forall t, (t \in [seq s <- steps n | s.2 \in ys]) = (t \in goal_states ys x).
Proof.
move=> xy t; rewrite /goal_states !mem_filter mem_steps !andbT.
case tY: (t.2 \in ys); rewrite ?andTb ?andFb //.
apply: esym; apply/eqP => tx; move: xy; by rewrite -tx tY.
Qed.

Lemma mem_Rx R ys x s :
  (s \in (if x \in ys then reach_to (steps n) R (goal_states ys x)
          else reach_to (steps n) R [seq t <- steps n | t.2 \in ys]))
  = (s \in reach_to (steps n) R (goal_states ys x)).
Proof.
case: ifP => // /negbT xy.
apply/(reach_toP _ _ (mem_steps n))/(reach_toP _ _ (mem_steps n)) => -[t tg st];
  exists t => //; move: tg; by rewrite (mem_goal _ _ xy).
Qed.

Lemma last_neq (x : 'I_n) (p : seq (bool * 'I_n)) :
  uniq (x :: map snd p) -> p != [::] -> last x (map snd p) != x.
Proof.
case: p => [//|[d v] p] /andP[xn _] _.
apply: (contraNneq _ xn) => <-.
exact: (mem_last v (map snd p)).
Qed.

(* An open walk from x to a vertex y of ys, y <> x, gives a first step from x to a
   state that reaches the goal. *)
Lemma open_reach {G} {Dp Sp : pred 'I_n} {ys x y p} :
  steps_ok G x p -> topen Dp Sp p -> last x (map snd p) = y -> y \in ys -> y != x ->
  exists2 s, first_ok G x s & s \in reach_to (steps n) (bb G Dp Sp) (goal_states ys x).
Proof.
case: p => [|[d v] p'] W O L yY yx.
  by have Lx : x = y := L; move: yx; rewrite -Lx eqxx.
case/andP: W => Wd W'.
exists (d, v); first exact: Wd.
apply/(reach_toP _ _ (mem_steps n)); exists (last (d, v) p').
  rewrite /goal_states mem_filter mem_steps andbT.
  have -> : (last (d, v) p').2 = y by rewrite -L -(last_map snd).
  by rewrite yY yx.
apply/connectP; exists p' => //.
rewrite path_bb; apply/andP; split; [exact: W' | exact: O].
Qed.

(* Conversely, such a state gives an open walk. *)
Lemma reach_open {G} {Dp Sp : pred 'I_n} {ys x s} :
  first_ok G x s -> s \in reach_to (steps n) (bb G Dp Sp) (goal_states ys x) ->
  exists p, [/\ steps_ok G x p, topen Dp Sp p, last x (map snd p) \in ys
              & last x (map snd p) != x].
Proof.
move=> fo /(reach_toP _ _ (mem_steps n))[t tg /connectP[p' P E]]; subst t.
case: s fo P tg => d v fo P tg.
rewrite path_bb in P; case/andP: P => W' O.
have Lv : (last (d, v) p').2 = last x (map snd ((d, v) :: p')) by rewrite -(last_map snd).
exists ((d, v) :: p'); split.
- by apply/andP; split; [exact: fo | exact: W'].
- exact: O.
- by move: tg; rewrite /goal_states mem_filter Lv => /andP[/andP[yY _] _].
- by move: tg; rewrite /goal_states mem_filter Lv => /andP[/andP[_ yx] _].
Qed.

(* The search decides whether ss blocks every path from xs to ys, for every graph. *)
Lemma blocks_all_relP G xs ys ss :
  reflect (blocks_all G [set x in xs] [set y in ys] [set s in ss])
          (dsep_rel G (bbl G (anc_of G ss) ss) xs ys).
Proof.
have Dup : forall u v, edge G u v ->
    (fun w => w \in anc_of G ss) v -> (fun w => w \in anc_of G ss) u.
  by move=> u v e; exact: (anc_up G ss u v e).
rewrite /dsep_rel /dsep_core /bbl.
apply: (iffP allP) => [H x y | H x xX].
- rewrite !inE => xX yY p sp; apply: contraT; rewrite -topen_blocks => O.
  case/and4P: sp => ne W U /eqP L.
  have yx : y != x by rewrite -L; exact: (last_neq _ _ U ne).
  have [s fo sR] := open_reach W O L yY yx.
  move/from_okP: (H x xX) => Hx.
  by move: (Hx s fo); rewrite mem_Rx sR.
- apply/from_okP => s fo; rewrite mem_Rx; apply/negP => sR.
  have [p [W O Y yx]] := reach_open fo sR.
  have xy : x != last x (map snd p) by rewrite eq_sym.
  have [q /andP[sq Oq]] := shorten_top Dup _ _ _ _ (ltnSn (size p)) W O erefl xy.
  have xX' : x \in [set x in xs] by rewrite inE.
  have yY' : last x (map snd p) \in [set y in ys] by rewrite inE.
  move: Oq; rewrite topen_blocks => /negP; apply.
  exact: (H x _ xX' yY' q sq).
Qed.

(* The reflection lemma: the fast check decides d-separation, for every graph. *)
Theorem dsepfP G xs ys ss :
  reflect (dsep G [set x in xs] [set y in ys] [set s in ss]) (dsepf G xs ys ss).
Proof.
rewrite /dsepf -disjoint3_seqE; exact: (andPP idP (blocks_all_relP G xs ys ss)).
Qed.

(* The fast check equals R2's check (DSepCheck.v), for every graph. *)
Theorem dsepf_dsepb G xs ys ss : dsepf G xs ys ss = dsepb G xs ys ss.
Proof. by apply/idP/idP => [/dsepfP H | /dsepP H]; [apply/dsepP | apply/dsepfP]. Qed.

(* Acyclicity (Graph.v [acyclic]: no directed cycle), computed: no edge u -> v with v an
   ancestor of u. *)
Definition no_back G (u : 'I_n) (Ru : seq 'I_n) : bool :=
  all (fun v => ~~ edge G u v || (v \notin Ru)) (verts n).

Definition acyclicb G : bool := all (fun u => no_back G u (anc_of G [:: u])) (verts n).

Theorem acyclicbP G : reflect (acyclic G) (acyclicb G).
Proof.
apply: (iffP allP) => [H v p | A u _].
  apply/negP => /and3P[P U E].
  case/orP: (allP (H (last v p) (mem_verts _)) v (mem_verts v)).
    by rewrite E.
  rewrite anc_ofP has_seq1 => /negP; apply.
  by apply/connectP; exists p.
change (all (fun v => ~~ edge G u v || (v \notin anc_of G [:: u])) (verts n)).
apply/allP => v _; apply/orP.
case E: (edge G u v); [right | by left].
rewrite anc_ofP has_seq1; apply/negP => /connectP[p P L].
move: E; rewrite L; case/shortenP: P => q Q U _ E.
by move/negP: (A v q); apply; rewrite Q U E.
Qed.

End Check.
