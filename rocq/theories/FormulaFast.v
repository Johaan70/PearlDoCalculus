(* Phase V, unit V5, R8: the shortcuts of the corpus check are the direct definitions of
   FormulaSem.v, over the field operations of a number field R.
   * [px_fast_def]: P_x(w) read from the aggregated table of the solutions of M_x
     ([ptab]) is the direct P_x(w) ([px_def]), for every set W of observed vertices.
   * [ptab_ofE]: the memo tables of the do-sets give the same tables.
   * [ceval_compile]: the value of the compiled formula ([ceval], with every fP read from
     its table) is the direct value of the formula ([feval], CORPUS.md 5.3), with the
     same zero-denominator flag, at every environment in range. *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From mathcomp Require Import fintype bigop ssralg ssrnum.
From Stdlib Require Import BinNat.
From PearlRocq Require Import CorpusFormat FormulaSem FormulaList FormulaR.

Unset Printing Implicit Defensive.

Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Lemma feval_fP {F} (o : fops F) c t Ys Zs Xs :
  feval c o t (fP Ys Zs Xs)
  = (fdiv o (px_def c o Xs t (Ys ++ Zs) t) (px_def c o Xs t Zs t), fis0 o (px_def c o Xs t Zs t)).
Proof. by []. Qed.

Lemma fp_entryE {F} (o : fops F) c ds pm Ys Zs Xs s :
  fp_entry o c ds pm Ys Zs Xs s
  = (frat o (wq (ptab_of c ds pm Xs s) (Ys ++ Zs) s) (wq (ptab_of c ds pm Xs s) Zs s),
     N.eqb (wq (ptab_of c ds pm Xs s) Zs s) N0).
Proof. by []. Qed.

Lemma ceval_cP {F} (o : fops F) c t vs tb :
  ceval o c t (cP vs tb) = nth (fzero o, true) tb (mr (ccards c vs) (restr t vs)).
Proof. by []. Qed.

Section Fast.
Variables (R : numFieldType) (n : nat) (es : seq (nat * nat)) (L : seq nat).
Variables (card : seq nat) (laws : seq (seq rational)) (tables : seq (seq nat)).
Variable c : cmodel.
Hypothesis Hc : c = cm_of (n, es, L) (card, laws, tables).
Hypotheses (UL : uniq L) (Ln : all (fun l => (l < n)%nat) L).
Hypothesis LO : all (fun l => law_ok (cv card l).+1 (nth [::] laws (index l L))) L.

Local Notation lawv l := (nth [::] laws (index l L)).

Definition weight (s : seq nat) : N :=
  prodN [seq nth N0 (nth [::] [seq law_wts (lawv v) | v <- iota 0 n] l) (nth 0 s l) | l <- L].

Lemma c_bgw_E : c_bgw c = [seq (s, weight s) | s <- assigns (bgcards c)].
Proof. by rewrite Hc. Qed.

Lemma c_D_E : c_D c = prodN [seq law_den (lawv l) | l <- L].
Proof. by rewrite Hc. Qed.

Lemma bgcards_E : bgcards c = [seq (if v \in L then cv card v else 0).+1 | v <- iota 0 n].
Proof. by rewrite Hc. Qed.

Lemma c_card_E : c_card c = card. Proof. by rewrite Hc. Qed.
Lemma c_L_E : c_L c = L. Proof. by rewrite Hc. Qed.
Lemma c_n_E : c_n c = n. Proof. by rewrite Hc. Qed.

Lemma c_lawr_E (l : nat) : (l < n)%nat -> nth [::] (c_lawr c) l = lawv l.
Proof. by move=> ln; rewrite Hc /= (nth_map 0) ?size_iota // nth_iota. Qed.

Lemma D_neq0 : toR (c_D c) != 0 :> R.
Proof.
rewrite c_D_E toR_prod big_map prodf_seq_neq0; apply/allP => l lL /=.
exact: (law_den_R0 R _ _ (allP LO l lL)).
Qed.

(* The weight of a background over D is its probability P(u) (SP08 p. 1944). *)
Lemma weight_PuF s : s \in assigns (bgcards c) ->
  toR (weight s) / toR (c_D c) = PuF c (Rops R) s :> R.
Proof.
move=> sA.
have sL l : l \in L -> (nth 0 s l < size (lawv l))%nat.
  move=> lL; have/and3P [/eqP -> _ _] := allP LO l lL.
  have ln : (l < n)%nat := allP Ln l lL.
  move: sA; rewrite mem_assigns => /all2_ltP [_ H]; move: (H l).
  rewrite bgcards_E size_map size_iota (nth_map 0) ?size_iota // nth_iota // add0n lL.
  by move/(_ ln).
rewrite /weight c_D_E !toR_prod !big_map -prodf_div /PuF fprodR big_map c_L_E.
apply: eq_big_seq => l lL; have ln : (l < n)%nat := allP Ln l lL.
rewrite (nth_map 0) ?size_iota // nth_iota // add0n lawvalR c_lawr_E //.
rewrite /law_wts (nth_map (0, 1)%nat) ?sL //.
have/and3P [_ pos _] := allP LO l lL.
have qin : nth (0, 1)%nat (lawv l) (nth 0 s l) \in lawv l by apply: mem_nth; exact: sL.
by rewrite (ratR_wt R _ _ pos qin).
Qed.

Lemma agree_mask a W w : all (fun v => (v < n)%nat && (v \notin L)) W ->
  agreel W (mask c a) w = agreel W a w.
Proof.
move=> Wo; apply: eq_in_all => v vW; have/andP [vn vL] := allP Wo v vW.
by rewrite /mask c_L_E c_n_E (nth_map 0) ?size_iota // nth_iota // add0n (negbTE vL).
Qed.

Lemma aggregate_wq (l : seq (seq nat * N)) W w : wq (aggregate l) W w = wq l W w.
Proof. exact: (aggregate_sum (fun k => agreel W k w)). Qed.

Lemma wq_ptab Xs x W w : all (fun v => (v < n)%nat && (v \notin L)) W ->
  wq (ptab c Xs x) W w
  = sumN [seq weight s | s <- assigns (bgcards c) & agreel W (csol c Xs x s) w].
Proof.
move=> Wo; rewrite /ptab aggregate_wq /wq c_bgw_E.
elim: (assigns (bgcards c)) => [|s l IH] //=.
by rewrite agree_mask //; case: ifP => _; rewrite ?sumN_cons IH.
Qed.

(* The shortcut P_x(w) is the direct P_x(w). *)
Theorem px_fast_def Xs x W w : all (fun v => (v < n)%nat && (v \notin L)) W ->
  px_fast c (Rops R) (ptab c Xs x) W w = px_def c (Rops R) Xs x W w.
Proof.
move=> Wo; rewrite /px_fast fratR wq_ptab // toR_sum big_map big_filter mulr_suml.
rewrite /px_def fsumR big_map big_filter !big_seq_cond.
by apply: eq_bigr => s /andP [sA _]; exact: weight_PuF.
Qed.

(* ---------------------------------------------------------------------------- *)
(* The memo tables and the compiled formula.                                    *)

Lemma cval_ext Xs x x' s : {in Xs, forall v, nth 0 x v = nth 0 x' v} ->
  forall a v, cval c Xs x s a v = cval c Xs x' s a v.
Proof. by move=> H a v; rewrite /cval; case: ifP => // vX; rewrite H. Qed.

Lemma csol_ext Xs x x' s : {in Xs, forall v, nth 0 x v = nth 0 x' v} ->
  csol c Xs x s = csol c Xs x' s.
Proof.
move=> H; rewrite /csol; case: (c_topo c); first exact: one_pass_ext (cval_ext H).
by apply: eq_iter => a; rewrite /jstep; apply: eq_map => v; exact: cval_ext H a v.
Qed.

Lemma ptab_ext Xs x x' : {in Xs, forall v, nth 0 x v = nth 0 x' v} ->
  ptab c Xs x = ptab c Xs x'.
Proof.
move=> H; rewrite /ptab; congr aggregate; apply: eq_map => sw.
by rewrite (csol_ext _ _ _ _ H).
Qed.

(* The memo tables of the do-sets ds give the tables of [ptab]. *)
Theorem ptab_ofE ds Xs t : inr card t -> ptab_of c ds (pmemo c ds) Xs t = ptab c Xs t.
Proof.
move=> rt; rewrite /ptab_of; case: ifP => // XD.
rewrite /pmemo (nth_map [::]) ?index_mem // nth_index //.
rewrite nth_map_assigns; last by rewrite -mem_assigns /ccards c_card_E; exact: restr_assigns.
by apply: ptab_ext => v vX; rewrite /restr upd_env_restr vX.
Qed.

Lemma wq_ext pt W s t : {in W, forall v, nth 0 s v = nth 0 t v} -> wq pt W s = wq pt W t.
Proof.
move=> H; rewrite /wq; congr sumN; congr map; apply: eq_filter => kw.
exact: agreel_ext.
Qed.

(* The entry of an fP table at the values of an environment is the direct value of the
   fP term there (SP08 p. 1953). *)
Lemma ceval_fP ds Ys Zs Xs t : inr card t ->
  formula_wf n L (fP Ys Zs Xs) ->
  ceval (Rops R) c t (cP (Ys ++ Zs ++ Xs) (fp_table (Rops R) c ds (pmemo c ds) (Ys, Zs, Xs)))
  = feval c (Rops R) t (fP Ys Zs Xs).
Proof.
move=> rt /= /and5P [/andP [_ Yo] /andP [_ Zo] _ _ _].
have Wo : all (fun v => (v < n)%nat && (v \notin L)) (Ys ++ Zs) by rewrite all_cat Yo Zo.
set vs := Ys ++ Zs ++ Xs.
rewrite ceval_cP /fp_table /fp_table3 /= -/vs.
rewrite nth_map_assigns; last by rewrite -mem_assigns /ccards c_card_E; exact: restr_assigns.
set t' := upd_env _ vs _.
have rt' : inr card t'.
  apply: upd_env_inr; first exact: zeros_inr.
  by rewrite -mem_assigns c_card_E; exact: restr_assigns.
have agr v : v \in vs -> nth 0 t' v = nth 0 t v.
  by move=> vv; rewrite /t' /restr upd_env_restr vv.
have s1 : {in Ys ++ Zs, forall v, nth 0 t' v = nth 0 t v}.
  by move=> v vYZ; apply: agr; rewrite /vs catA mem_cat vYZ.
have s2 : {in Zs, forall v, nth 0 t' v = nth 0 t v}.
  by move=> v vZ; apply: agr; rewrite /vs !mem_cat vZ orbT.
have s3 : {in Xs, forall v, nth 0 t' v = nth 0 t v}.
  by move=> v vX; apply: agr; rewrite /vs !mem_cat vX !orbT.
rewrite fp_entryE ptab_ofE // (ptab_ext _ _ _ s3) (wq_ext _ s1) (wq_ext _ s2).
rewrite feval_fP fdivR fis0R -(px_fast_def Xs t _ t Wo) -(px_fast_def Xs t _ t Zo).
rewrite /px_fast !fratR div_div_same ?D_neq0 //.
by rewrite mulf_eq0 invr_eq0 (negbTE D_neq0) orbF toR_eq0.
Qed.

Lemma compile_fP {F} (o : fops F) ds pm ks ts Ys Zs Xs :
  compile_with o c ds pm ks ts (fP Ys Zs Xs)
  = cP (Ys ++ Zs ++ Xs) (lookup ks ts (Ys, Zs, Xs) [::] (fp_table o c ds pm)).
Proof. by []. Qed.

Lemma ceval_fSum {F} (o : fops F) t Vs f :
  ceval o c t (cSum Vs f)
  = (fsum o (unzip1 [seq ceval o c (upd_env t Vs vals) f | vals <- assigns (ccards c Vs)]),
     has snd [seq ceval o c (upd_env t Vs vals) f | vals <- assigns (ccards c Vs)]).
Proof. by []. Qed.

Lemma feval_fSum {F} (o : fops F) t Vs f :
  feval c o t (fSum Vs f)
  = (fsum o (unzip1 [seq feval c o (upd_env t Vs vals) f | vals <- assigns (ccards c Vs)]),
     has snd [seq feval c o (upd_env t Vs vals) f | vals <- assigns (ccards c Vs)]).
Proof. by []. Qed.

Lemma ceval_with ds ks f t : formula_wf n L f -> inr card t ->
  ceval (Rops R) c t
    (compile_with (Rops R) c ds (pmemo c ds) ks (map (fp_table (Rops R) c ds (pmemo c ds)) ks) f)
  = feval c (Rops R) t f.
Proof.
elim: f t => [|Ys Zs Xs|f1 IH1 f2 IH2|f1 IH1 f2 IH2|Vs f1 IH] t wf rt.
- by [].
- by rewrite compile_fP lookupE ceval_fP.
- by move: wf => /= /andP [w1 w2]; rewrite /= (IH1 t w1 rt) (IH2 t w2 rt).
- by move: wf => /= /andP [w1 w2]; rewrite /= (IH1 t w1 rt) (IH2 t w2 rt).
- move: wf => /= /andP [_ w1].
  have E : [seq ceval (Rops R) c (upd_env t Vs vals)
                  (compile_with (Rops R) c ds (pmemo c ds) ks
                     (map (fp_table (Rops R) c ds (pmemo c ds)) ks) f1)
           | vals <- assigns (ccards c Vs)]
         = [seq feval c (Rops R) (upd_env t Vs vals) f1 | vals <- assigns (ccards c Vs)].
    apply/eq_in_map => vals vA; apply: IH => //; apply: upd_env_inr => //.
    by rewrite -mem_assigns -c_card_E.
  have -> : compile_with (Rops R) c ds (pmemo c ds) ks
              (map (fp_table (Rops R) c ds (pmemo c ds)) ks) (fSum Vs f1)
          = cSum Vs (compile_with (Rops R) c ds (pmemo c ds) ks
                       (map (fp_table (Rops R) c ds (pmemo c ds)) ks) f1) by [].
  by rewrite ceval_fSum feval_fSum E.
Qed.

(* The compiled formula has the direct value of the formula (CORPUS.md 5.3), with the same
   zero-denominator flag, at every environment in range. *)
Theorem ceval_compile ds f t : formula_wf n L f -> inr card t ->
  ceval (Rops R) c t (compile (Rops R) c ds (pmemo c ds) f) = feval c (Rops R) t f.
Proof. exact: ceval_with. Qed.

End Fast.
