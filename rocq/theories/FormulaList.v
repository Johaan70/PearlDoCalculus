(* Phase V, unit V5, R8: lemmas about the lists of FormulaSem.v. The value lists of
   [assigns] are exactly the lists of values in range ([mem_assigns]), without repetition
   ([assigns_uniq]), and [mr] is the position of a value list in it ([nth_assigns_mr]);
   updates of environments ([upd_env_restr], [upd_env_inr]); one pass of the equations
   along a topological order gives a solution ([one_pass_fix]); the aggregation of
   weights keeps every sum ([aggregate_sum]); a marginal read from its value tree is the
   sum of the weights that agree ([marg_wq]); a table found in the memo of subformulas
   is that of the formula ([memo_find_ok]). Lemmas of finite combinatorics, not readings
   of a source. *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From Stdlib Require Import BinNat Lia.
From PearlRocq Require Import CorpusFormat VTree FormulaSem.

Unset Printing Implicit Defensive.

(* ---------------------------------------------------------------------------- *)
(* Value lists.                                                                 *)

Lemma all2_ltP (s t : seq nat) :
  reflect (size s = size t /\ forall i, i < size t -> nth 0 s i < nth 0 t i)
          (all2 (fun a b => a < b) s t).
Proof.
elim: s t => [|a s IH] [|b t] /=.
- by constructor; split => // i; rewrite ltn0.
- by constructor => -[].
- by constructor => -[].
- apply: (iffP andP) => [[ab /IH [S H]] | [[S] H]].
    split; first by rewrite S.
    by case=> [|i] //= /H.
  split; first exact: (H 0 (ltn0Sn _)).
  by apply/IH; split => // i it; exact: (H i.+1 it).
Qed.

Lemma mem_assigns (cs s : seq nat) : (s \in assigns cs) = all2 (fun a b => a < b) s cs.
Proof.
elim: cs s => [|c cs IH] [|a t] /=.
- by rewrite mem_seq1.
- by rewrite mem_seq1.
- by apply/negbTE/allpairsP => -[[i s] [_ _ E]].
- apply/allpairsP/andP => [[[i s] /= [iI sA [-> ->]]] | [ac tA]].
    split; last by rewrite -IH.
    by move: iI; rewrite mem_iota => /andP [_]; rewrite add0n.
  by exists (a, t); rewrite /= mem_iota add0n ac IH.
Qed.

Lemma assigns_uniq (cs : seq nat) : uniq (assigns cs).
Proof.
elim: cs => [|c cs IH] //=.
apply: allpairs_uniq => //; first exact: iota_uniq.
by move=> [i s] [j t] _ _ /= [-> ->].
Qed.

Lemma size_assigns (cs : seq nat) : size (assigns cs) = foldr muln 1 cs.
Proof. by elim: cs => [|c cs IH] //=; rewrite size_allpairs size_iota IH. Qed.

Lemma mr_lt (cs vs : seq nat) : all2 (fun a b => a < b) vs cs -> mr cs vs < foldr muln 1 cs.
Proof.
elim: cs vs => [|c cs IH] [|a t] //= /andP [ac /IH H].
set P := foldr muln 1 cs.
apply: (@leq_trans (a.+1 * P)); first by rewrite mulSn addnC ltn_add2r.
by rewrite leq_mul2r ac orbT.
Qed.

Lemma nth_flatten_map {T : Type} (x0 : T) (f : nat -> seq T) (l : seq nat) k a j :
  (forall i, size (f i) = k) -> a < size l -> j < k ->
  nth x0 (flatten (map f l)) (a * k + j) = nth x0 (f (nth 0 l a)) j.
Proof.
move=> Sf; elim: l a => [|i l IH] [|a] //= al jk.
  by rewrite mul0n add0n nth_cat Sf jk.
rewrite nth_cat Sf mulSn -addnA ltnNge leq_addr /= addKn.
exact: IH.
Qed.

(* The value list at position [mr cs vs] of [assigns cs] is vs. *)
Theorem nth_assigns_mr (cs vs : seq nat) :
  all2 (fun a b => a < b) vs cs -> nth [::] (assigns cs) (mr cs vs) = vs.
Proof.
elim: cs vs => [|c cs IH] [|a t] //= /andP [ac tA].
have mrlt : mr cs t < size (assigns cs) by rewrite size_assigns; exact: mr_lt.
have Sf : forall i, size [seq i :: s | s <- assigns cs] = size (assigns cs).
  by move=> i; rewrite size_map.
rewrite -size_assigns (@nth_flatten_map _ [::] _ (iota 0 c) _ a (mr cs t) Sf) ?size_iota //.
cbv beta.
by rewrite (nth_map [::]) // nth_iota // add0n IH.
Qed.

Lemma nth_map_assigns {T : Type} (d : T) (g : seq nat -> T) (cs vs : seq nat) :
  all2 (fun a b => a < b) vs cs -> nth d [seq g s | s <- assigns cs] (mr cs vs) = g vs.
Proof.
move=> H; rewrite (nth_map [::]) ?nth_assigns_mr //.
by rewrite size_assigns; exact: mr_lt.
Qed.

(* ---------------------------------------------------------------------------- *)
(* Environments.                                                                *)

(* Every value of the environment a is in the value set of its vertex. *)
Definition inr (card : seq nat) (a : seq nat) : Prop := forall v, nth 0 a v < (cv card v).+1.

Lemma upd_env_cons (t : seq nat) u Vs a vals :
  upd_env t (u :: Vs) (a :: vals) = upd_env (set_nth 0 t u a) Vs vals.
Proof. by []. Qed.

Lemma upd_env_restr (t s Vs : seq nat) v :
  nth 0 (upd_env t Vs [seq nth 0 s w | w <- Vs]) v = if v \in Vs then nth 0 s v else nth 0 t v.
Proof.
elim: Vs t => [|u Vs IH] t //=.
rewrite upd_env_cons IH nth_set_nth /= in_cons.
by case: eqP => [-> | _]; case: (_ \in Vs).
Qed.

Lemma upd_env_inr (card t Vs vals : seq nat) :
  inr card t -> all2 (fun a b => a < b) vals (cards card Vs) -> inr card (upd_env t Vs vals).
Proof.
elim: Vs vals t => [|u Vs IH] [|a vals] t //= Ht /andP [au H].
rewrite upd_env_cons; apply: IH H => v.
by rewrite nth_set_nth /=; case: eqP => [-> | _] //; exact: Ht.
Qed.

Lemma restr_assigns (card s Vs : seq nat) :
  inr card s -> [seq nth 0 s v | v <- Vs] \in assigns (cards card Vs).
Proof. by move=> H; rewrite mem_assigns; elim: Vs => //= v Vs ->; rewrite (H v). Qed.

Lemma zeros_inr (card : seq nat) k : inr card (nseq k 0).
Proof. by move=> v; rewrite nth_nseq; case: ifP. Qed.

Lemma agreel_ext (W a s t : seq nat) : {in W, forall v, nth 0 s v = nth 0 t v} ->
  agreel W a s = agreel W a t.
Proof. by move=> H; rewrite /agreel; apply: eq_in_all => v vW; rewrite H. Qed.

(* ---------------------------------------------------------------------------- *)
(* One pass along a topological order.                                          *)

Section OnePass.
Variables (P : nat -> seq nat) (Fv : seq nat -> nat -> nat).
Hypothesis Floc : forall a b v, {in P v, forall p, nth 0 a p = nth 0 b p} -> Fv a v = Fv b v.

(* After one pass along ord, every vertex of ord (and of seen) satisfies its equation,
   when the parents of each vertex come before it. *)
Theorem one_pass_fix ord : forall seen a,
  chk P seen ord -> uniq ord -> all (fun v => v \notin seen) ord ->
  (forall w, w \in seen -> nth 0 a w = Fv a w /\ {subset P w <= seen}) ->
  forall w, (w \in seen) || (w \in ord) -> nth 0 (one_pass Fv ord a) w = Fv (one_pass Fv ord a) w.
Proof.
elim: ord => [|v r IH] seen a.
  move=> _ _ _ H w Hw; have {}Hw : w \in seen by move: Hw; rewrite in_nil orbF.
  by case: (H w Hw).
move=> /= /andP [Pv C] /andP [vr U] /andP [vs D] H w Hw.
pose a1 := set_nth 0 a v (Fv a v).
have a1E u : u != v -> nth 0 a1 u = nth 0 a u.
  by move=> uv; rewrite /a1 nth_set_nth /= (negbTE uv).
have neqv u : u \in seen -> u != v by move=> us; apply: contraNneq vs => <-.
apply: (IH (v :: seen) a1 C U).
- apply/allP => u ur; rewrite in_cons negb_or (allP D u ur) andbT.
  by apply: contraNneq vr => <-.
- move=> u; rewrite in_cons => /orP [/eqP -> | us].
    split; last by move=> p pP; rewrite in_cons (allP Pv p pP) orbT.
    rewrite /a1 nth_set_nth /= eqxx; apply: Floc => p pP.
    by rewrite a1E // neqv // (allP Pv p pP).
  have [E S] := H u us; split; last by move=> p /S pin; rewrite in_cons pin orbT.
  rewrite a1E ?neqv // E; apply: Floc => p /S pin.
  by rewrite a1E // neqv.
- by move: Hw; rewrite !in_cons; case: (w == v); case: (w \in seen).
Qed.

Lemma one_pass_cons ord a u :
  one_pass Fv (u :: ord) a = one_pass Fv ord (set_nth 0 a u (Fv a u)).
Proof. by []. Qed.

Lemma one_pass_lt (bnd : nat -> nat) ord a : (forall b v, Fv b v < bnd v) ->
  (forall v, nth 0 a v < bnd v) -> forall v, nth 0 (one_pass Fv ord a) v < bnd v.
Proof.
move=> Fb; elim: ord a => [|u r IH] a ab; first exact: ab.
rewrite one_pass_cons; apply: IH => w; rewrite nth_set_nth /=.
by case: eqP => [-> | _]; [exact: Fb | exact: ab].
Qed.

End OnePass.

Lemma one_pass_ext (F1 F2 : seq nat -> nat -> nat) ord a :
  (forall b v, F1 b v = F2 b v) -> one_pass F1 ord a = one_pass F2 ord a.
Proof. by move=> E; elim: ord a => [|v r IH] a //=; rewrite E IH. Qed.

(* ---------------------------------------------------------------------------- *)
(* Aggregated weights and memo tables.                                          *)

Lemma sumN_cons (a : N) (l : seq N) : sumN (a :: l) = N.add a (sumN l).
Proof. by []. Qed.

Lemma ins_sum (Pk : pred (seq nat)) k w t :
  sumN [seq e.2 | e <- ins k w t & Pk e.1]
  = N.add (if Pk k then w else N0) (sumN [seq e.2 | e <- t & Pk e.1]).
Proof.
elim: t => [|e t IH] /=; first by case: (Pk k).
case: eqP => [-> | _] /=.
  by case: (Pk e.1) => /=; rewrite ?sumN_cons /=; lia.
by case: (Pk e.1) => /=; rewrite ?sumN_cons ?IH; lia.
Qed.

Theorem aggregate_sum (Pk : pred (seq nat)) (l : seq (seq nat * N)) :
  sumN [seq kw.2 | kw <- aggregate l & Pk kw.1] = sumN [seq kw.2 | kw <- l & Pk kw.1].
Proof.
elim: l => [|kw l IH] //=.
by rewrite ins_sum IH; case: (Pk kw.1); rewrite ?sumN_cons.
Qed.

(* ---------------------------------------------------------------------------- *)
(* Environments, value trees and marginals.                                     *)

Lemma upd_env_notin (t Vs vals : seq nat) v :
  v \notin Vs -> nth 0 (upd_env t Vs vals) v = nth 0 t v.
Proof.
elim: Vs vals t => [|u Vs IH] [|a vals] t; try by move=> _; rewrite /upd_env.
rewrite in_cons negb_or => /andP [vu vV].
by rewrite upd_env_cons IH // nth_set_nth /= (negbTE vu).
Qed.

(* Setting the values vals on the vertices vs, then reading them back. *)
Lemma restr_upd_uniq (t vs vals : seq nat) :
  uniq vs -> size vals = size vs -> restr (upd_env t vs vals) vs = vals.
Proof.
elim: vs vals t => [|u vs IH] vals t U S.
  by case: vals S.
case: vals S => [|a vals] // /succn_inj S.
case/andP: U => uv U.
rewrite /restr /= upd_env_cons; congr (_ :: _); last exact: IH.
by rewrite upd_env_notin // nth_set_nth /= eqxx.
Qed.

(* An environment set from the values of s on vs agrees with s on every part of vs. *)
Lemma restr_upd_sub (t s vs A : seq nat) : {subset A <= vs} ->
  restr (upd_env t vs (restr s vs)) A = restr s A.
Proof.
move=> H; rewrite /restr; apply/eq_in_map => v vA.
by rewrite upd_env_restr (H v vA).
Qed.

(* Two environments that agree at v outside Vs agree at v after setting Vs. *)
Lemma upd_env_congr (t t' Vs ws : seq nat) v : size ws = size Vs ->
  (v \notin Vs -> nth 0 t v = nth 0 t' v) ->
  nth 0 (upd_env t Vs ws) v = nth 0 (upd_env t' Vs ws) v.
Proof.
elim: Vs ws t t' => [|u Vs IH] ws t t' S H.
  by case: ws S H => // _ H; apply: H.
case: ws S => [|a ws] // /succn_inj S.
rewrite !upd_env_cons; apply: IH => // vV.
rewrite !nth_set_nth /=; case: eqP => // vu.
by apply: H; rewrite in_cons negb_or vV andbT; apply/eqP.
Qed.

Lemma agreel_restr (W a w : seq nat) : agreel W a w = (restr a W == restr w W).
Proof.
rewrite /agreel /restr; apply/allP/eqP => [H | H v vW].
  by apply/eq_in_map => v vW; apply/eqP; exact: H.
apply/eqP; move/eq_in_map: H; apply.
exact: vW.
Qed.

(* The marginal of a table of weights at the values of w on vs is the sum of the
   weights that agree with w on vs. *)
Theorem marg_wq (cs vs : seq nat) (pt : seq (seq nat * N)) (w : seq nat) :
  all2 (fun a b => a < b) (restr w vs) cs -> vget N0 (restr w vs) (marg cs vs pt) = wq pt vs w.
Proof.
move=> Hp; rewrite /marg /wq.
have Sk k : size (restr k vs) = size (restr w vs) by rewrite /restr !size_map.
suff -> : forall t, vget N0 (restr w vs)
      (foldl (fun t kw => vupd N0 (N.add kw.2) (restr kw.1 vs) t) t pt)
    = N.add (vget N0 (restr w vs) t) (sumN [seq kw.2 | kw <- pt & agreel vs kw.1 w]).
  by rewrite vget_build.
elim: pt => [|kw pt IH] t /=; first by rewrite /sumN /=; lia.
rewrite IH vget_upd ?Sk // -agreel_restr.
by case: (agreel vs kw.1 w); rewrite /sumN /=; lia.
Qed.

(* ---------------------------------------------------------------------------- *)
(* Tables of subformulas made once.                                             *)

Lemma formula_eqbP (f g : formula) : formula_eqb f g -> f = g.
Proof.
elim: f g => [|a b c|f1 IH1 f2 IH2|f1 IH1 f2 IH2|a f1 IH]
             [|a' b' c'|g1 g2|g1 g2|a' g1] //=.
- by case/and3P => /eqP -> /eqP -> /eqP ->.
- by case/andP => /IH1 -> /IH2 ->.
- by case/andP => /IH1 -> /IH2 ->.
- by case/andP => /eqP -> /IH ->.
Qed.

(* Every table of the memo has the property P. *)
Fixpoint memo_ok {A} (P : formula -> vtree A -> Prop) (m : seq (formula * vtree A)) : Prop :=
  if m is p :: m' then P p.1 p.2 /\ memo_ok P m' else True.

Lemma memo_find_ok {F} (P : formula -> vtree (F * bool) -> Prop) f (m : memo F) t :
  memo_ok P m -> memo_find f m = Some t -> P f t.
Proof.
elim: m => [|p m IH] //= [Pp Hm].
case: ifP => [/formula_eqbP E [<-] | _ /(IH Hm)] //.
by rewrite -E.
Qed.
