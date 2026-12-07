(* Phase V, unit V5, R8: the shortcuts of the corpus check are the direct definitions of
   FormulaSem.v, over the field operations of a number field R, and the check computes
   R3's probabilities.
   * [px_fast_def]: P_x(w) read from the aggregated table of the solutions of M_x
     ([ptab]) is the direct P_x(w) ([px_def]), for every set W of observed vertices.
   * [ptab_ofE]: the memo tables of the do-sets give the same tables.
   * [ceval_compile]: the value of the compiled formula ([ceval], with every fP read from
     its table) is the direct value of the formula ([feval], CORPUS.md 5.3), with the
     same zero-denominator flag, at every environment in range.
   * [px_fast_Pdo]: the shortcut P_x(w) is R3's [Pdo] (with FormulaLink.v).
   * [model_eval_spec]: every result of the evaluation of a formula case in a model
     ([model_eval] over R) is, at its environment s, the direct value of the formula, its
     zero-denominator flag, and R3's P_x(y) = [Pdo] of the model as an R3 model. *)
From Stdlib Require Import BinNat.
From PearlRocq Require Import Graph Model CorpusGraph CorpusFormat FormulaSem FormulaList.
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

Lemma ceval_cP {F} (o : fops F) c t vs tb :
  ceval o c t (cP vs tb) = nth (fzero o, true) tb (mr (ccards c vs) (restr t vs)).
Proof. by []. Qed.

Lemma ceval_cMul {F} (o : fops F) c t f1 f2 :
  ceval o c t (cMul f1 f2)
  = (fmul o (ceval o c t f1).1 (ceval o c t f2).1, (ceval o c t f1).2 || (ceval o c t f2).2).
Proof. by []. Qed.

Lemma ceval_cDiv {F} (o : fops F) c t f1 f2 :
  ceval o c t (cDiv f1 f2)
  = (fdiv o (ceval o c t f1).1 (ceval o c t f2).1,
     [|| (ceval o c t f1).2, (ceval o c t f2).2 | fis0 o (ceval o c t f2).1]).
Proof. by []. Qed.

Lemma ceval_cSum {F} (o : fops F) c t Vs f :
  ceval o c t (cSum Vs f)
  = (fsum o (unzip1 [seq ceval o c (upd_env t Vs vals) f | vals <- assigns (ccards c Vs)]),
     has snd [seq ceval o c (upd_env t Vs vals) f | vals <- assigns (ccards c Vs)]).
Proof. by []. Qed.

Lemma compile_fP {F} (o : fops F) c ds pm ks ts Ys Zs Xs :
  compile_with o c ds pm ks ts (fP Ys Zs Xs)
  = cP (Ys ++ Zs ++ Xs) (lookup ks ts (Ys, Zs, Xs) [::] (fp_table o c ds pm)).
Proof. by []. Qed.

Lemma compile_fMul {F} (o : fops F) c ds pm ks ts f1 f2 :
  compile_with o c ds pm ks ts (fMul f1 f2)
  = cMul (compile_with o c ds pm ks ts f1) (compile_with o c ds pm ks ts f2).
Proof. by []. Qed.

Lemma compile_fDiv {F} (o : fops F) c ds pm ks ts f1 f2 :
  compile_with o c ds pm ks ts (fDiv f1 f2)
  = cDiv (compile_with o c ds pm ks ts f1) (compile_with o c ds pm ks ts f2).
Proof. by []. Qed.

Lemma compile_fSum {F} (o : fops F) c ds pm ks ts Vs f :
  compile_with o c ds pm ks ts (fSum Vs f) = cSum Vs (compile_with o c ds pm ks ts f).
Proof. by []. Qed.

Lemma fp_entryE {F} (o : fops F) c ds pm Ys Zs Xs s :
  fp_entry o c ds pm Ys Zs Xs s
  = (frat o (wq (ptab_of c ds pm Xs s) (Ys ++ Zs) s) (wq (ptab_of c ds pm Xs s) Zs s),
     N.eqb (wq (ptab_of c ds pm Xs s) Zs s) N0).
Proof. by []. Qed.

Lemma fp_tableE {F} (o : fops F) c ds pm Ys Zs Xs :
  fp_table o c ds pm (Ys, Zs, Xs)
  = [seq fp_entry o c ds pm Ys Zs Xs (upd_env (nseq (c_n c) 0%nat) (Ys ++ Zs ++ Xs) vals)
    | vals <- assigns (ccards c (Ys ++ Zs ++ Xs))].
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

Lemma wq_ext pt W s t : {in W, forall v, nth 0%nat s v = nth 0%nat t v} ->
  wq pt W s = wq pt W t.
Proof.
move=> H; rewrite /wq; congr (sumN _); congr (map _ _); apply: eq_filter => kw.
by apply: agreel_ext.
Qed.

(* The entry of an fP table at the values of an environment is the direct value of the
   fP term there (SP08 p. 1953). *)
Lemma ceval_fP ds Ys Zs Xs t : inr card t ->
  formula_wf n L (fP Ys Zs Xs) ->
  ceval (Rops R) c t (cP (Ys ++ Zs ++ Xs) (fp_table (Rops R) c ds (pmemo c ds) (Ys, Zs, Xs)))
  = feval c (Rops R) t (fP Ys Zs Xs).
Proof.
move=> rt; rewrite formula_wf_fP => /and5P [/andP [_ Yo] /andP [_ Zo] _ _ _].
have Wo : all (fun v => (v < n)%nat && (v \notin L)) (Ys ++ Zs) by rewrite all_cat Yo Zo.
rewrite ceval_cP fp_tableE.
have rA : all2 (fun a b => (a < b)%nat) (restr t (Ys ++ Zs ++ Xs)) (ccards c (Ys ++ Zs ++ Xs)).
  by rewrite /ccards c_card_E -mem_assigns; exact: restr_assigns.
rewrite (nth_map_assigns _ _ _ _ rA).
set t' := upd_env _ (Ys ++ Zs ++ Xs) _.
have agr v : v \in Ys ++ Zs ++ Xs -> nth 0%nat t' v = nth 0%nat t v.
  by move=> vv; rewrite /t' /restr upd_env_restr vv.
have s1 : {in Ys ++ Zs, forall v, nth 0%nat t' v = nth 0%nat t v}.
  by move=> v vYZ; apply: agr; rewrite catA mem_cat vYZ.
have s2 : {in Zs, forall v, nth 0%nat t' v = nth 0%nat t v}.
  by move=> v vZ; apply: agr; rewrite !mem_cat vZ orbT.
have s3 : {in Xs, forall v, nth 0%nat t' v = nth 0%nat t v}.
  by move=> v vX; apply: agr; rewrite !mem_cat vX !orbT.
have rt' : inr card t'.
  apply: upd_env_inr; first exact: zeros_inr.
  by rewrite -mem_assigns; exact: restr_assigns.
rewrite fp_entryE (ptab_ofE _ _ _ rt') (ptab_ext _ _ _ s3).
rewrite (wq_ext _ _ _ _ s1) (wq_ext _ _ _ _ s2).
rewrite feval_fP fdivR fis0R -(px_fast_def Xs t _ t Wo) -(px_fast_def Xs t _ t Zo).
rewrite /px_fast !fratR div_div_same ?D_neq0 //.
by rewrite mulf_eq0 invr_eq0 (negbTE D_neq0) orbF toR_eq0.
Qed.

Lemma ceval_with ds ks f t : formula_wf n L f -> inr card t ->
  ceval (Rops R) c t
    (compile_with (Rops R) c ds (pmemo c ds) ks (map (fp_table (Rops R) c ds (pmemo c ds)) ks) f)
  = feval c (Rops R) t f.
Proof.
elim: f t => [|Ys Zs Xs|f1 IH1 f2 IH2|f1 IH1 f2 IH2|Vs f1 IH] t wf rt.
- by [].
- by rewrite compile_fP lookupE ceval_fP.
- move: wf; rewrite formula_wf_fMul => /andP [w1 w2].
  by rewrite compile_fMul ceval_cMul feval_fMul (IH1 t w1 rt) (IH2 t w2 rt).
- move: wf; rewrite formula_wf_fDiv => /andP [w1 w2].
  by rewrite compile_fDiv ceval_cDiv feval_fDiv (IH1 t w1 rt) (IH2 t w2 rt).
- move: wf; rewrite formula_wf_fSum => /andP [_ w1].
  rewrite compile_fSum ceval_cSum feval_fSum.
  have E : [seq ceval (Rops R) c (upd_env t Vs vals)
                  (compile_with (Rops R) c ds (pmemo c ds) ks
                     (map (fp_table (Rops R) c ds (pmemo c ds)) ks) f1)
           | vals <- assigns (ccards c Vs)]
         = [seq feval c (Rops R) (upd_env t Vs vals) f1 | vals <- assigns (ccards c Vs)].
    apply/eq_in_map => vals vA; apply: IH => //; apply: upd_env_inr => //.
    by rewrite -mem_assigns -c_card_E.
  by rewrite E.
Qed.

(* The compiled formula has the direct value of the formula (CORPUS.md 5.3), with the same
   zero-denominator flag, at every environment in range. *)
Theorem ceval_compile ds f t : formula_wf n L f -> inr card t ->
  ceval (Rops R) c t (compile (Rops R) c ds (pmemo c ds) f) = feval c (Rops R) t f.
Proof. by move=> wf rt; exact: (ceval_with ds (undup (fp_keys f)) f t wf rt). Qed.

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

Lemma model_eval_2 {F} (o : fops F) X Y f :
  (model_eval o (n, es, L) X Y f (card, laws, tables)).2
  = results_with o c X Y (extra n X Y f) (dsof X f) (pmemo c (dsof X f))
      (compile o c (dsof X f) (pmemo c (dsof X f)) f).
Proof. by rewrite Hc. Qed.

Lemma result_at_val {F} (o : fops F) ds pm cf X Y E xy ev :
  (result_at o c ds pm cf X Y E xy ev).1.1.1.2 = (ceval o c (env_of c X Y E xy ev) cf).1.
Proof. by []. Qed.

Lemma result_at_flag {F} (o : fops F) ds pm cf X Y E xy ev :
  (result_at o c ds pm cf X Y E xy ev).1.2 = (ceval o c (env_of c X Y E xy ev) cf).2.
Proof. by []. Qed.

Lemma result_at_px {F} (o : fops F) ds pm cf X Y E xy ev :
  (result_at o c ds pm cf X Y E xy ev).1.1.2
  = px_fast c o (ptab_of c ds pm X (env_of c X Y E xy ev)) Y (env_of c X Y E xy ev).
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
exists (env_of c X Y (extra n X Y f) p.1 p.2); split => //.
- by rewrite result_at_val ceval_compile.
- by rewrite result_at_flag ceval_compile.
- rewrite result_at_px ptab_ofE // px_fast_Pdo //.
  by move=> v _; exact: rs.
Qed.

End Fast.
