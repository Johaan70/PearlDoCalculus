(* Phase V, unit V5, R8: the shortcuts of the corpus check are the direct definitions of
   FormulaSem.v, over the field operations of a number field R, and the check computes
   R3's probabilities.
   * [px_fast_def]: P_x(w) read from the aggregated table of the solutions of M_x
     ([ptab]) is the direct P_x(w) ([px_def]), for every set W of observed vertices.
   * [ptab_ofE]: the memo tables of the do-sets give the same tables.
   * [dpt_spec]: the table of a formula over its free vertices, made from the tables of its
     subformulas (each distinct subformula once), gives at every environment in range the
     direct value of the formula ([feval], CORPUS.md 5.3) and its zero-denominator flag.
   * [model_positive_spec]: the positivity check is P(v) > 0 for every v (CORPUS.md 5.2).
   * [px_fast_Pdo]: the shortcut P_x(w) is R3's [Pdo] (with FormulaLink.v).
   * [model_eval_spec]: every result of the evaluation of a formula case in a model
     ([model_eval] over R) is, at its environment s, the direct value of the formula, its
     zero-denominator flag, and R3's P_x(y) = [Pdo] of the model as an R3 model. *)
From Stdlib Require Import BinNat.
From PearlRocq Require Import Graph Model CorpusGraph CorpusFormat VTree FormulaSem FormulaList.
From PearlRocq Require Import FormulaR FormulaLink.
(* MathComp last: CorpusFormat re-exports ssrbool, whose [inE] would hide finset's. *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From mathcomp Require Import fintype finfun finset bigop ssralg ssrnum.

Unset Printing Implicit Defensive.

Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(* One step of each definition, as equations. *)
Lemma feval_fP {F} (o : fops F) c t Ys Zs Xs :
  feval c o t (fP Ys Zs Xs)
  = (fdiv o (px_def c o Xs t (Ys ++ Zs) t) (px_def c o Xs t Zs t), fis0 o (px_def c o Xs t Zs t)).
Proof. by []. Qed.

Lemma feval_fMul {F} (o : fops F) c t f1 f2 :
  feval c o t (fMul f1 f2)
  = (fmul o (feval c o t f1).1 (feval c o t f2).1, (feval c o t f1).2 || (feval c o t f2).2).
Proof. by []. Qed.

Lemma feval_fDiv {F} (o : fops F) c t f1 f2 :
  feval c o t (fDiv f1 f2)
  = (fdiv o (feval c o t f1).1 (feval c o t f2).1,
     [|| (feval c o t f1).2, (feval c o t f2).2 | fis0 o (feval c o t f2).1]).
Proof. by []. Qed.

Lemma feval_fSum {F} (o : fops F) c t Vs f :
  feval c o t (fSum Vs f)
  = (fsum o (unzip1 [seq feval c o (upd_env t Vs vals) f | vals <- assigns (ccards c Vs)]),
     has snd [seq feval c o (upd_env t Vs vals) f | vals <- assigns (ccards c Vs)]).
Proof. by []. Qed.

Lemma formula_wf_fP n L Ys Zs Xs :
  formula_wf n L (fP Ys Zs Xs)
  = [&& obs_set n L Ys, obs_set n L Zs, obs_set n L Xs, disj Ys Zs, disj Ys Xs & disj Zs Xs].
Proof. by []. Qed.

Lemma formula_wf_fMul n L f1 f2 :
  formula_wf n L (fMul f1 f2) = formula_wf n L f1 && formula_wf n L f2.
Proof. by []. Qed.

Lemma formula_wf_fDiv n L f1 f2 :
  formula_wf n L (fDiv f1 f2) = formula_wf n L f1 && formula_wf n L f2.
Proof. by []. Qed.

Lemma formula_wf_fSum n L Vs f :
  formula_wf n L (fSum Vs f) = obs_set n L Vs && formula_wf n L f.
Proof. by []. Qed.

Section Fast.
Variables (R : numFieldType) (n : nat) (es : seq (nat * nat)) (L : seq nat).
Variables (card : seq nat) (laws : seq (seq rational)) (tables : seq (seq nat)).
Variable c : cmodel.
Hypothesis Hc : c = cm_of (n, es, L) (card, laws, tables).
Hypothesis Ln : all (fun l => (l < n)%nat) L.
Hypothesis LO : all (fun l => law_ok (cv card l).+1 (nth [::] laws (index l L))) L.

Local Notation lawl l := (nth [::] laws (index l L)).

(* The weight of a background assignment s: the product of the weights of its values. *)
Definition weight (s : seq nat) : N :=
  prodN [seq nth N0 (nth [::] [seq law_wts (lawl v) | v <- iota 0 n] l) (nth 0%nat s l) | l <- L].

Lemma c_bgw_E : c_bgw c = [seq (s, weight s) | s <- assigns (bgcards c)].
Proof. by rewrite Hc. Qed.

Lemma c_D_E : c_D c = prodN [seq law_den (lawl l) | l <- L].
Proof. by rewrite Hc. Qed.

Lemma bgcards_E : bgcards c = [seq (if v \in L then cv card v else 0%nat).+1 | v <- iota 0 n].
Proof. by rewrite Hc. Qed.

Lemma c_card_E : c_card c = card. Proof. by rewrite Hc. Qed.
Lemma c_L_E : c_L c = L. Proof. by rewrite Hc. Qed.
Lemma c_n_E : c_n c = n. Proof. by rewrite Hc. Qed.

Lemma c_lawr_E (l : nat) : (l < n)%nat -> nth [::] (c_lawr c) l = lawl l.
Proof.
move=> ln; rewrite Hc.
have -> : c_lawr (cm_of (n, es, L) (card, laws, tables)) = [seq lawl v | v <- iota 0 n] by [].
by rewrite (nth_map 0%nat) ?size_iota // nth_iota.
Qed.

Lemma D_neq0 : toR (c_D c) != 0 :> R.
Proof.
rewrite c_D_E toR_prod big_map prodf_seq_neq0; apply/allP => l lL.
by rewrite implyTb; exact: (law_den_R0 R _ _ (allP LO l lL)).
Qed.

(* The weight of a background over D is its probability P(u) (SP08 p. 1944). *)
Lemma weight_PuF s : s \in assigns (bgcards c) ->
  toR (weight s) / toR (c_D c) = PuF c (Rops R) s :> R.
Proof.
move=> sA.
have sL l : l \in L -> (nth 0%nat s l < size (lawl l))%nat.
  move=> lL; have/and3P [/eqP -> _ _] := allP LO l lL.
  have ln : (l < n)%nat := allP Ln l lL.
  move: sA; rewrite mem_assigns => /all2_ltP [_ H]; move: (H l).
  rewrite bgcards_E size_map size_iota (nth_map 0%nat) ?size_iota // nth_iota // add0n lL.
  by move/(_ ln).
rewrite /weight c_D_E !toR_prod !big_map -prodf_div /PuF fprodR big_map c_L_E.
apply: eq_big_seq => l lL; have ln : (l < n)%nat := allP Ln l lL.
rewrite (nth_map 0%nat) ?size_iota // nth_iota // add0n lawvalR c_lawr_E //.
rewrite /law_wts (nth_map (0, 1)%nat) ?sL //.
have/and3P [_ pos _] := allP LO l lL.
have qin : nth (0, 1)%nat (lawl l) (nth 0%nat s l) \in lawl l.
  by apply: mem_nth; exact: sL.
by rewrite (ratR_wt R _ _ pos qin).
Qed.

Lemma omask_nth a v : (v < n)%nat -> v \notin L -> nth 0%nat (omask c a) v = nth 0%nat a v.
Proof.
move=> vn vL; rewrite /omask c_L_E c_n_E (nth_map 0%nat) ?size_iota //; cbv beta.
by rewrite nth_iota // add0n (negbTE vL).
Qed.

Lemma agree_mask a W w : all (fun v => (v < n)%nat && (v \notin L)) W ->
  agreel W (omask c a) w = agreel W a w.
Proof.
move=> Wo; rewrite /agreel; apply: eq_in_all => v vW; have/andP [vn vL] := allP Wo v vW.
by rewrite omask_nth.
Qed.

Lemma aggregate_wq (l : seq (seq nat * N)) W w : wq (aggregate l) W w = wq l W w.
Proof. exact: (aggregate_sum (fun k => agreel W k w)). Qed.

Lemma wq_ptab Xs x W w : all (fun v => (v < n)%nat && (v \notin L)) W ->
  wq (ptab c Xs x) W w
  = sumN [seq weight s | s <- assigns (bgcards c) & agreel W (csol c Xs x s) w].
Proof.
move=> Wo; rewrite /ptab aggregate_wq /wq c_bgw_E.
elim: (assigns (bgcards c)) => [|s l IH] //=.
rewrite agree_mask //; case: ifP => _ /=; last exact: IH.
by rewrite !sumN_cons IH.
Qed.

(* The shortcut P_x(w) is the direct P_x(w). *)
Theorem px_fast_def Xs x W w : all (fun v => (v < n)%nat && (v \notin L)) W ->
  px_fast c (Rops R) (ptab c Xs x) W w = px_def c (Rops R) Xs x W w.
Proof.
move=> Wo; rewrite /px_fast fratR wq_ptab // toR_sum big_map big_filter mulr_suml.
rewrite /px_def fsumR big_map big_filter [LHS]big_seq_cond [RHS]big_seq_cond.
by apply: eq_bigr => s /andP [sA _]; exact: weight_PuF.
Qed.

(* ---------------------------------------------------------------------------- *)
(* The memo tables and the compiled formula.                                    *)

Lemma cval_ext Xs x x' s : {in Xs, forall v, nth 0%nat x v = nth 0%nat x' v} ->
  forall a v, cval c Xs x s a v = cval c Xs x' s a v.
Proof. by move=> H a v; rewrite /cval; case: ifP => // vX; rewrite H. Qed.

Lemma csol_ext Xs x x' s : {in Xs, forall v, nth 0%nat x v = nth 0%nat x' v} ->
  csol c Xs x s = csol c Xs x' s.
Proof.
move=> H; rewrite /csol; case: (c_topo c).
  by apply: one_pass_ext => b v; exact: (cval_ext _ _ _ _ H).
apply: eq_iter => a; rewrite /jstep; apply: eq_map => v; exact: (cval_ext _ _ _ _ H).
Qed.

Lemma ptab_ext Xs x x' : {in Xs, forall v, nth 0%nat x v = nth 0%nat x' v} ->
  ptab c Xs x = ptab c Xs x'.
Proof.
move=> H; rewrite /ptab; congr (aggregate _); apply: eq_map => sw.
by rewrite (csol_ext _ _ _ _ H).
Qed.

(* The memo tables of the do-sets ds give the tables of [ptab]. *)
Theorem ptab_ofE ds Xs t : inr card t -> ptab_of c ds (pmemo c ds) Xs t = ptab c Xs t.
Proof.
move=> rt; rewrite /ptab_of; case: ifP => // XD.
rewrite /pmemo (nth_map [::]) ?index_mem // nth_index //.
have rA : all2 (fun a b => (a < b)%nat) (restr t Xs) (ccards c Xs).
  by rewrite /ccards c_card_E -mem_assigns; exact: restr_assigns.
rewrite (nth_map_assigns _ _ _ _ rA).
by apply: ptab_ext => v vX; rewrite /restr upd_env_restr vX.
Qed.

Lemma restr_lt s vs : inr card s -> all2 (fun a b => (a < b)%nat) (restr s vs) (ccards c vs).
Proof. by move=> rs; rewrite /ccards c_card_E -mem_assigns; exact: restr_assigns. Qed.

Lemma upd_restr_inr Xs s : inr card s -> inr card (upd_env (zenv c) Xs (restr s Xs)).
Proof.
move=> rs; apply: upd_env_inr; first exact: zeros_inr.
by rewrite -mem_assigns; exact: restr_assigns.
Qed.

Lemma upd_restr_agree Xs s :
  {in Xs, forall v, nth 0%nat (upd_env (zenv c) Xs (restr s Xs)) v = nth 0%nat s v}.
Proof. by move=> v vX; rewrite /restr upd_env_restr vX. Qed.

(* The table of M_x read at the values of s on Xs, from the memo, is that of M_x at s. *)
Lemma ptab_of_restr ds Xs s : inr card s ->
  ptab_of c ds (pmemo c ds) Xs (upd_env (zenv c) Xs (restr s Xs)) = ptab c Xs s.
Proof.
move=> rs; rewrite (ptab_ofE _ _ _ (upd_restr_inr Xs s rs)).
exact: (ptab_ext _ _ _ (upd_restr_agree Xs s)).
Qed.

(* ---------------------------------------------------------------------------- *)
(* The tables of the subformulas.                                               *)

Local Notation o := (Rops R).

(* A table of the formula f over its free vertices: at the values of every environment s
   in range, the value of f and its zero-denominator flag ([feval], CORPUS.md 5.3). *)
Definition fspec (f : formula) (t : vtree (R * bool)) : Prop :=
  forall s, inr card s -> vget (dflt o) (restr s (fvs f)) t = feval c o s f.

(* The table of an fP term (SP08 p. 1953: P_x(y, z) / P_x(z)). *)
Lemma fp_tree_spec ds Ys Zs Xs : formula_wf n L (fP Ys Zs Xs) ->
  fspec (fP Ys Zs Xs) (fp_tree o c ds (pmemo c ds) Ys Zs Xs).
Proof.
rewrite formula_wf_fP => /and5P [/andP [_ Yo] /andP [_ Zo] _ _ _] s rs.
have -> : fvs (fP Ys Zs Xs) = undup (Ys ++ Zs ++ Xs) by [].
have Wo : all (fun v => (v < n)%nat && (v \notin L)) (Ys ++ Zs) by rewrite all_cat Yo Zo.
rewrite /fp_tree; cbv zeta.
rewrite (vget_build _ _ _ _ (restr_lt s (undup (Ys ++ Zs ++ Xs)) rs)).
cbv beta zeta.
set s' := upd_env (zenv c) (undup (Ys ++ Zs ++ Xs)) _.
have agr v : v \in Ys ++ Zs ++ Xs -> nth 0%nat s' v = nth 0%nat s v.
  by move=> vv; rewrite /s' /restr upd_env_restr mem_undup vv.
have r1 : restr s' Xs = restr s Xs.
  by rewrite /restr; apply/eq_in_map => v vX; apply: agr; rewrite !mem_cat vX !orbT.
have r2 : restr s' (Ys ++ Zs) = restr s (Ys ++ Zs).
  by rewrite /restr; apply/eq_in_map => v vYZ; apply: agr; rewrite catA mem_cat vYZ.
have r3 : restr s' Zs = restr s Zs.
  by rewrite /restr; apply/eq_in_map => v vZ; apply: agr; rewrite !mem_cat vZ /= orbT.
rewrite r1 r2 r3 (vget_build _ _ _ _ (restr_lt s Xs rs)) (vget_build _ _ _ _ (restr_lt s Xs rs)).
cbv beta.
rewrite (marg_wq _ _ _ _ (restr_lt s (Ys ++ Zs) rs)) (marg_wq _ _ _ _ (restr_lt s Zs rs)).
rewrite (ptab_of_restr _ _ _ rs).
rewrite feval_fP fdivR fis0R -(px_fast_def Xs s _ s Wo) -(px_fast_def Xs s _ s Zo).
rewrite /px_fast !fratR div_div_same ?D_neq0 //.
by rewrite mulf_eq0 invr_eq0 (negbTE D_neq0) orbF toR_eq0.
Qed.

(* The table of a product or a quotient. *)
Lemma node2_spec op f f1 f2 t1 t2 :
  fspec f1 t1 -> fspec f2 t2 -> {subset fvs f1 <= fvs f} -> {subset fvs f2 <= fvs f} ->
  (forall s, op (feval c o s f1) (feval c o s f2) = feval c o s f) ->
  fspec f (node2 o c op (fvs f) (fvs f1) (fvs f2) t1 t2).
Proof.
move=> S1 S2 sub1 sub2 E s rs.
rewrite /node2 (vget_build _ _ _ _ (restr_lt s (fvs f) rs)).
cbv beta zeta.
rewrite !restr_upd_sub //.
by rewrite (S1 s rs) (S2 s rs); exact: E.
Qed.

(* The table of a sum: the inner sum may rebind a vertex free outside it. *)
Lemma nodesum_spec Vs f1 t1 : fspec f1 t1 ->
  fspec (fSum Vs f1) (nodesum o c (fvs (fSum Vs f1)) Vs (fvs f1) t1).
Proof.
move=> S1 s rs.
rewrite /nodesum (vget_build _ _ _ _ (restr_lt s (fvs (fSum Vs f1)) rs)).
cbv beta zeta; rewrite feval_fSum.
set s' := upd_env (zenv c) (fvs (fSum Vs f1)) _.
have -> : [seq vget (dflt o) (restr (upd_env s' Vs ws) (fvs f1)) t1 | ws <- assigns (ccards c Vs)]
        = [seq feval c o (upd_env s Vs ws) f1 | ws <- assigns (ccards c Vs)].
  apply/eq_in_map => ws wsA.
  have wr : all2 (fun a b => (a < b)%nat) ws (cards card Vs).
    by rewrite -mem_assigns -c_card_E.
  have Sw : size ws = size Vs by case/all2_ltP: wr => -> _; rewrite /cards size_map.
  have rs' : inr card (upd_env s Vs ws) by apply: upd_env_inr.
  rewrite -(S1 _ rs'); congr (vget _ _ _); rewrite /restr; apply/eq_in_map => v vf.
  apply: upd_env_congr => // vV.
  have vin : v \in fvs (fSum Vs f1) by rewrite /fvs mem_undup /= mem_filter vV -mem_undup.
  by rewrite /s' /restr upd_env_restr vin.
by [].
Qed.

(* The table of f, with every subformula tabulated once, is the value of f at every
   environment in range (CORPUS.md 5.3), with its zero-denominator flag. *)
Theorem dpt_spec ds f m : formula_wf n L f -> memo_ok fspec m ->
  fspec f (dpt o c ds (pmemo c ds) f m).1 /\ memo_ok fspec (dpt o c ds (pmemo c ds) f m).2.
Proof.
elim: f m => [|Ys Zs Xs|f1 IH1 f2 IH2|f1 IH1 f2 IH2|Vs f1 IH] m wf Hm /=;
  (case E: (memo_find _ m) => [t|] /=;
   [by split => //; exact: (memo_find_ok fspec _ _ _ Hm E) | ]).
- have N : fspec fOne (VLeaf (fone o, false)) by move=> s _; exact: erefl.
  by split => //; split.
- have N := fp_tree_spec ds Ys Zs Xs wf.
  by split => //; split.
- move: wf; rewrite formula_wf_fMul => /andP [w1 w2].
  have [S1 M1] := IH1 m w1 Hm.
  have [S2 M2] := IH2 _ w2 M1.
  have sub1 : {subset fvs f1 <= fvs (fMul f1 f2)}.
    by move=> v; rewrite /fvs !mem_undup /= mem_cat => ->.
  have sub2 : {subset fvs f2 <= fvs (fMul f1 f2)}.
    by move=> v; rewrite /fvs !mem_undup /= mem_cat => ->; rewrite orbT.
  have N := node2_spec (mulr o) (fMul f1 f2) f1 f2 _ _ S1 S2 sub1 sub2 (fun s => erefl).
  by split => //; split.
- move: wf; rewrite formula_wf_fDiv => /andP [w1 w2].
  have [S1 M1] := IH1 m w1 Hm.
  have [S2 M2] := IH2 _ w2 M1.
  have sub1 : {subset fvs f1 <= fvs (fDiv f1 f2)}.
    by move=> v; rewrite /fvs !mem_undup /= mem_cat => ->.
  have sub2 : {subset fvs f2 <= fvs (fDiv f1 f2)}.
    by move=> v; rewrite /fvs !mem_undup /= mem_cat => ->; rewrite orbT.
  have N := node2_spec (divr o) (fDiv f1 f2) f1 f2 _ _ S1 S2 sub1 sub2 (fun s => erefl).
  by split => //; split.
- move: wf; rewrite formula_wf_fSum => /andP [_ w1].
  have [S1 M1] := IH m w1 Hm.
  have N := nodesum_spec Vs f1 _ S1.
  by split => //; split.
Qed.

(* The weights of M_x on Y, read at the values of s, give P_x(y). *)
Lemma py_tree_px ds X Y s : inr card s ->
  frat o (vget N0 (restr s Y) (vget vnil (restr s X) (py_tree c ds (pmemo c ds) X Y))) (c_D c)
  = px_fast c o (ptab c X s) Y s.
Proof.
move=> rs; rewrite /py_tree (vget_build _ _ _ _ (restr_lt s X rs)).
cbv beta; rewrite (marg_wq _ _ _ _ (restr_lt s Y rs)).
by rewrite (ptab_of_restr _ _ _ rs).
Qed.

(* The model is positive exactly when P(v) > 0 for every assignment v of the observed
   vertices (CORPUS.md 5.2; P(v) is P_x(v) with X empty, SP08 p. 1944). *)
Theorem model_positive_spec :
  model_positive c =
  all (fun vals => 0 < px_def c o [::] (zenv c) (observed_vs n L)
                         (upd_env (zenv c) (observed_vs n L) vals))
      (assigns (ccards c (observed_vs n L))).
Proof.
rewrite /model_positive; cbv zeta; rewrite c_n_E c_L_E.
apply: eq_in_all => vals vA; cbv beta.
set obs := observed_vs n L.
have Uo : uniq obs by rewrite /obs /observed_vs; apply: filter_uniq; exact: iota_uniq.
have Oo : all (fun v => (v < n)%nat && (v \notin L)) obs.
  apply/allP => v; rewrite /obs /observed_vs mem_filter mem_iota leq0n add0n /= andbC.
  exact: id.
have vr : all2 (fun a b => (a < b)%nat) vals (ccards c obs) by rewrite -mem_assigns.
have Sv : size vals = size obs by case/all2_ltP: vr => -> _; rewrite /ccards /cards size_map.
have E : restr (upd_env (zenv c) obs vals) obs = vals by rewrite restr_upd_uniq.
have Dp : 0 < toR (c_D c) :> R by rewrite lt0r D_neq0 /toR ler0n.
rewrite -[X in vget _ X _]E marg_wq ?E // -px_fast_def // /px_fast fratR.
by rewrite pmulr_lgt0 ?invr_gt0 // toR_gt0.
Qed.

(* ---------------------------------------------------------------------------- *)
(* The check computes R3's probabilities.                                       *)

(* The shortcut P_x(w) is R3's P_x(w) (Pearl09 eq. (7), p. 108; SP08 p. 1944). *)
Theorem px_fast_Pdo Xs x W w :
  acyclic (cgraph n es L) -> uniq L ->
  all (fun v => (v < n)%nat && (v \notin L)) W ->
  {in W, forall v, (nth 0%nat w v < (cv card v).+1)%nat} ->
  px_fast c (Rops R) (ptab c Xs x) W w
  = Pdo (cpcm R n es L card laws tables) [set v : 'I_n | nat_of_ord v \in Xs] (afin n card x)
        [set v : 'I_n | nat_of_ord v \in W] (afin n card w).
Proof.
move=> AG UL Wo Win; rewrite px_fast_def // Hc.
apply: px_def_Pdo => //; apply/allP => v vW.
by have/andP [vn _] := allP Wo v vW.
Qed.

Lemma model_eval_2 {F} (o' : fops F) X Y f :
  (model_eval o' (n, es, L) X Y f (card, laws, tables)).2
  = results_with o' c X Y (extra n X Y f) (fvs f)
      (dpt o' c (dsof X f) (pmemo c (dsof X f)) f [::]).1
      (py_tree c (dsof X f) (pmemo c (dsof X f)) X Y).
Proof. by rewrite Hc. Qed.

Lemma result_at_val {F} (o' : fops F) fv rt pyt X Y E xy ev :
  (result_at o' c fv rt pyt X Y E xy ev).1.1.1.2
  = (vget (dflt o') (restr (env_of c X Y E xy ev) fv) rt).1.
Proof. by []. Qed.

Lemma result_at_flag {F} (o' : fops F) fv rt pyt X Y E xy ev :
  (result_at o' c fv rt pyt X Y E xy ev).1.2
  = (vget (dflt o') (restr (env_of c X Y E xy ev) fv) rt).2.
Proof. by []. Qed.

Lemma result_at_px {F} (o' : fops F) fv rt pyt X Y E xy ev :
  (result_at o' c fv rt pyt X Y E xy ev).1.1.2
  = frat o' (vget N0 (restr (env_of c X Y E xy ev) Y)
               (vget vnil (restr (env_of c X Y E xy ev) X) pyt)) (c_D c).
Proof. by []. Qed.

(* Every result of the evaluation of a formula case in a model, over R, is at its
   environment s (in range): the direct value of the formula (CORPUS.md 5.3), its
   zero-denominator flag, and R3's P_x(y) of the model as an R3 model (Pearl09 eq. (7),
   p. 108; SP08 p. 1944). *)
Theorem model_eval_spec X Y f res :
  acyclic (cgraph n es L) -> uniq L -> obs_set n L Y -> formula_wf n L f ->
  res \in (model_eval (Rops R) (n, es, L) X Y f (card, laws, tables)).2 ->
  exists s, [/\ inr card s, res.1.1.1.2 = (feval c (Rops R) s f).1,
                res.1.2 = (feval c (Rops R) s f).2 &
                res.1.1.2 = Pdo (cpcm R n es L card laws tables)
                              [set v : 'I_n | nat_of_ord v \in X] (afin n card s)
                              [set v : 'I_n | nat_of_ord v \in Y] (afin n card s)].
Proof.
move=> AG UL OY wf; rewrite model_eval_2 /results_with.
case/allpairsP => p [pin evin ->]; cbv beta.
case/allpairsP: pin => q [q1 q2 qE].
have rs : inr card (env_of c X Y (extra n X Y f) p.1 p.2).
  rewrite /env_of qE.
  apply: upd_env_inr; last by rewrite -c_card_E -mem_assigns.
  apply: upd_env_inr; last by rewrite -c_card_E -mem_assigns.
  apply: upd_env_inr; last by rewrite -c_card_E -mem_assigns.
  exact: zeros_inr.
have Yo : all (fun v => (v < n)%nat && (v \notin L)) Y by case/andP: OY.
have [Sf _] := dpt_spec (dsof X f) f [::] wf I.
exists (env_of c X Y (extra n X Y f) p.1 p.2); split => //.
- by rewrite result_at_val (Sf _ rs).
- by rewrite result_at_flag (Sf _ rs).
- by rewrite result_at_px py_tree_px // px_fast_Pdo.
Qed.

End Fast.
