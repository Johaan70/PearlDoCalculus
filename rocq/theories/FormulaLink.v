(* Phase V, unit V5, R8: the link between the semantics of the formula cases
   (FormulaSem.v) and R3's models (Model.v). A corpus model (card, laws, tables) of a
   corpus graph (n, es, L) is an R3 model [cpcm] on R7's graph [cgraph n es L] (SP08
   Def. 1, p. 1943): every vertex v has the values 'I_card(v); the background variable of
   a latent vertex has its law, that of an observed vertex has one value; a latent vertex
   copies its background value, an observed vertex applies its table to its parents.
   Main theorem [px_def_Pdo]: for a model whose laws are well-formed, the computed P_x(w)
   ([px_def], over the field operations of R) is R3's probability under do,
   [Pdo cpcm X x W w] (Pearl09 eq. (7), p. 108; SP08 p. 1944). Reading 70. *)
From Stdlib Require Import BinNat.
From PearlRocq Require Import Graph DepFun Model CorpusGraph CorpusFormat FormulaSem.
From PearlRocq Require Import FormulaList FormulaR.
(* MathComp last: CorpusFormat re-exports ssrbool, whose [inE] would hide finset's. *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq path choice.
From mathcomp Require Import fintype fingraph finfun finset bigop ssralg ssrnum.

Unset Printing Implicit Defensive.

Import GRing.Theory Num.Theory.

(* In an acyclic graph, n rounds of the equations from any start give the solution (the
   argument of Model.v's [sol_eq], from an arbitrary assignment). *)
Lemma iter_step_sol {R : numFieldType} {k : nat} {G : Graph.graph k} (M : pcm R G) u a0 :
  acyclic G -> iter k (step M u) a0 = sol M u.
Proof.
move=> AG.
have fix_k j : forall w, (#|an G w| <= j)%nat ->
    iter j (step M u) a0 w = iter j.+1 (step M u) a0 w.
  elim: j => [|j IH] w le_wj.
    have h : (0 < #|an G w|)%nat by apply/card_gt0P; exists w; exact: an_refl.
    by rewrite ltnNge le_wj in h.
  rewrite iterS iterS !stepE.
  apply: mech_local => p ppa; apply: IH.
  by rewrite -ltnS; exact: leq_trans (an_parent_lt AG ppa) le_wj.
apply: (sol_unique AG) => v.
by rewrite (fix_k k v (card_an_le G v)) iterS stepE.
Qed.

(* ---------------------------------------------------------------------------- *)
(* Dependent assignments as lists of values.                                    *)

Section Reindex.
Variables (k : nat) (c : nat -> nat).

Definition tolist (u : {dffun forall v : 'I_k, 'I_(c v).+1}) : seq nat :=
  [seq nat_of_ord (u v) | v <- enum 'I_k].

Definition ofl (s : seq nat) : {dffun forall v : 'I_k, 'I_(c v).+1} :=
  finfun (fun v : 'I_k => inord (nth 0 s v)).

Lemma size_enum_k : size (enum 'I_k) = k.
Proof. exact: size_enum_ord. Qed.

Lemma size_tolist u : size (tolist u) = k.
Proof. by rewrite /tolist size_map size_enum_k. Qed.

Lemma tolist_nth u (v : 'I_k) : nth 0 (tolist u) v = u v.
Proof. by rewrite /tolist (nth_map v) ?size_enum_k ?ltn_ord // nth_ord_enum. Qed.

Lemma ofl_tolist u : ofl (tolist u) = u.
Proof. by apply/ffunP => v; rewrite /ofl ffunE tolist_nth inord_val. Qed.

Lemma ofl_val s (v : 'I_k) : s \in assigns [seq (c w).+1 | w <- iota 0 k] ->
  nat_of_ord (ofl s v) = nth 0 s v.
Proof.
rewrite mem_assigns => /all2_ltP [_ H].
have vk : (v < size [seq (c w).+1 | w <- iota 0 k])%nat by rewrite size_map size_iota ltn_ord.
have := H v vk; rewrite (nth_map 0%nat) ?size_iota ?ltn_ord // nth_iota ?ltn_ord // add0n => lt.
by rewrite /ofl ffunE inordK.
Qed.

Lemma tolist_assigns u : tolist u \in assigns [seq (c v).+1 | v <- iota 0 k].
Proof.
rewrite mem_assigns; apply/all2_ltP; split.
  by rewrite size_tolist size_map size_iota.
move=> i; rewrite size_map size_iota => ik.
rewrite (nth_map 0) ?size_iota // nth_iota // add0n.
by rewrite -[i]/(nat_of_ord (Ordinal ik)) tolist_nth ltn_ord.
Qed.

Lemma tolist_ofl s : s \in assigns [seq (c v).+1 | v <- iota 0 k] -> tolist (ofl s) = s.
Proof.
move=> sA; have /all2_ltP [S _] : all2 (fun a b => a < b)%nat s [seq (c v).+1 | v <- iota 0 k].
  by rewrite -mem_assigns.
apply: (@eq_from_nth _ 0); first by rewrite size_tolist S size_map size_iota.
move=> i; rewrite size_tolist => ik.
by rewrite -[i]/(nat_of_ord (Ordinal ik)) tolist_nth ofl_val.
Qed.

(* The sum over all dependent assignments is the sum over the value lists. *)
Theorem sum_tolist {R : numFieldType} (F : seq nat -> R) :
  (\sum_(u : {dffun forall v : 'I_k, 'I_(c v).+1}) F (tolist u)
   = \sum_(s <- assigns [seq (c v).+1 | v <- iota 0 k]) F s)%R.
Proof.
transitivity (\sum_(s <- map tolist (index_enum {dffun forall v : 'I_k, 'I_(c v).+1})) F s)%R.
  by rewrite big_map.
apply: perm_big; apply: uniq_perm.
- by rewrite map_inj_uniq ?index_enum_uniq //; exact: (can_inj ofl_tolist).
- exact: assigns_uniq.
move=> s; apply/mapP/idP => [[u _ ->] | sA]; first exact: tolist_assigns.
by exists (ofl s); [exact: mem_index_enum | rewrite tolist_ofl].
Qed.

End Reindex.

(* ---------------------------------------------------------------------------- *)
(* The R3 model of a corpus model.                                              *)

Section CorpusPCM.
Variables (R : numFieldType) (n : nat) (es : seq (nat * nat)) (L : seq nat).
Variables (card : seq nat) (laws : seq (seq rational)) (tables : seq (seq nat)).

Local Notation G := (cgraph n es L).
Local Notation cm := (cm_of (n, es, L) (card, laws, tables)).

(* The law of the latent vertex l (CORPUS.md 5.2: "one law per latent vertex, in
   increasing order of the vertex"); a law that is not well-formed is replaced by the
   point mass at 0, so that [cpcm] is a model in every case (reading 70). *)
Definition lawv (l : nat) : seq rational := nth [::] laws (index l L).
Definition lawR (l e : nat) : R :=
  if law_ok (cv card l).+1 (lawv l) then ratR (nth (0, 1)%nat (lawv l) e)
  else (((e == 0)%nat)%:R)%R.
(* The background law of vertex v: that of a latent vertex; 1 on the single background
   value of an observed vertex. *)
Definition blaw (v e : nat) : R := if v \in L then lawR v e else 1%R.
Definition bgc (v : nat) : nat := if v \in L then cv card v else 0.

(* The parents of v in G, in increasing order. *)
Definition parsO (v : 'I_n) : seq 'I_n :=
  [seq p <- enum 'I_n | (nat_of_ord p, nat_of_ord v) \in es].

(* The function of v (SP08 Def. 1, "f_i"): a latent vertex copies its background value;
   an observed vertex reads its table at the mixed-radix index of its parents' values
   (CORPUS.md 5.2). *)
Definition pmech (v : 'I_n) (a : {dffun forall w : 'I_n, 'I_(cv card w).+1})
    (e : 'I_(bgc v).+1) : 'I_(cv card v).+1 :=
  inord (if nat_of_ord v \in L then nat_of_ord e
         else nth 0 (nth [::] tables (index (nat_of_ord v) (observed_vs n L)))
                (mr (cards card (parents n es v)) [seq nat_of_ord (a p) | p <- parsO v])).

Lemma pmech_local v (a b : {dffun forall w : 'I_n, 'I_(cv card w).+1}) e :
  (forall w, w \in pa G v -> a w = b w) -> pmech v a e = pmech v b e.
Proof.
move=> H; rewrite /pmech; congr (inord _); case: ifP => // _.
congr (nth _ _ (mr _ _)); apply/eq_in_map => p; rewrite mem_filter => /andP [pv _].
by rewrite H // in_pa cgraph_edge.
Qed.

Lemma value_inh (v : 'I_n) : (0 < #|('I_(cv card v).+1 : finType)|)%nat.
Proof. by rewrite card_ord. Qed.

Lemma blaw_ge0 (v : 'I_n) (e : 'I_(bgc v).+1) : (0 <= blaw v e)%R.
Proof.
rewrite /blaw /lawR /ratR; case: ifP => _; last exact: ler01.
by case: ifP => _; rewrite ?divr_ge0 ?ler0n.
Qed.

Lemma blaw_sum1 (v : 'I_n) : (\sum_(e : 'I_(bgc v).+1) blaw v e)%R = 1%R.
Proof.
rewrite (sum_ord_iota (bgc v).+1 (blaw v)).
case vL: (nat_of_ord v \in L); last first.
  have -> : bgc v = 0%nat by rewrite /bgc vL.
  by rewrite (_ : iota 0 1 = [:: 0%nat]) // big_seq1 /blaw vL.
have -> : bgc v = cv card v by rewrite /bgc vL.
have E1 e : blaw v e = lawR v e by rewrite /blaw vL.
rewrite (eq_bigr _ (fun e _ => E1 e)).
case ok: (law_ok (cv card v).+1 (lawv v)).
  case/and3P: (ok) => /eqP S _ _.
  have E2 e : lawR v e = ratR (nth (0, 1)%nat (lawv v) e) by rewrite /lawR ok.
  rewrite (eq_bigr _ (fun e _ => E2 e)).
  rewrite -S -[RHS](law_sum1 R _ _ ok) [RHS](big_nth (0, 1)%nat) /index_iota subn0.
  by [].
have E3 e : lawR v e = (((e == 0)%nat)%:R)%R by rewrite /lawR ok.
rewrite (eq_bigr _ (fun e _ => E3 e)) /= big_cons /= big1_seq ?addr0 ?mulr1n //.
move=> e /andP [_]; rewrite mem_iota.
by case: e => [|e] //= _; rewrite mulr0n.
Qed.

(* The R3 model of the corpus model (SP08 Def. 1, p. 1943). *)
Definition cpcm : pcm R G :=
  PCM (fun v : 'I_n => ('I_(cv card v).+1 : finType)) value_inh
    (fun v : 'I_n => ('I_(bgc v).+1 : finType)) (fun v e => blaw v e) blaw_ge0 blaw_sum1
    pmech pmech_local.

Lemma mech_cpcm v a e : mech cpcm v a e = pmech v a e. Proof. by []. Qed.
Lemma bg_law_cpcm (v : 'I_n) e : bg_law cpcm v e = blaw v e. Proof. by []. Qed.

(* A value list as an assignment of R3, and its values. *)
Definition afin (a : seq nat) : {dffun forall v : 'I_n, 'I_(cv card v).+1} :=
  finfun (fun v : 'I_n => inord (nth 0 a v)).

Lemma afin_val a (v : 'I_n) : nat_of_ord (afin a v) = clamp card v (nth 0 a v).
Proof. by rewrite /afin /clamp ffunE /inord val_insubd. Qed.

Lemma clamp_id (v k : nat) : (k < (cv card v).+1)%nat -> clamp card v k = k.
Proof. by rewrite /clamp => ->. Qed.

Lemma val_inord_clamp (v k : nat) :
  nat_of_ord (inord k : 'I_(cv card v).+1) = clamp card v k.
Proof. by rewrite /clamp /inord val_insubd. Qed.

Lemma clamp_lt (v k : nat) : (clamp card v k < (cv card v).+1)%nat.
Proof. by rewrite /clamp; case: ifP. Qed.

Definition ufin (s : seq nat) := ofl n bgc s.

(* Facts about [cm]. *)
Lemma cm_n : c_n cm = n. Proof. by []. Qed.
Lemma cm_L : c_L cm = L. Proof. by []. Qed.
Lemma cm_card : c_card cm = card. Proof. by []. Qed.
Lemma cm_bgcards : bgcards cm = [seq (bgc v).+1 | v <- iota 0 n]. Proof. by []. Qed.

Lemma cm_pars (v : nat) : (v < n)%nat -> pars cm v = parents n es v.
Proof. by move=> vn; rewrite /pars /= (nth_map 0) ?size_iota // nth_iota. Qed.

Lemma cm_tabv (v : nat) : (v < n)%nat ->
  tabv cm v = nth [::] tables (index v (observed_vs n L)).
Proof. by move=> vn; rewrite /tabv /= (nth_map 0) ?size_iota // nth_iota. Qed.

Lemma cm_lawr (l : nat) : (l < n)%nat -> nth [::] (c_lawr cm) l = lawv l.
Proof. by move=> ln; rewrite /= (nth_map 0) ?size_iota // nth_iota. Qed.

Lemma parsO_val (v : 'I_n) : map (@nat_of_ord n) (parsO v) = parents n es v.
Proof. by rewrite /parsO /parents -val_enum_ord filter_map. Qed.

Section Solution.
Variables (Xs x s : seq nat).
Hypothesis sA : s \in assigns (bgcards cm).

Local Notation Mx := (submodel cpcm [set v : 'I_n | nat_of_ord v \in Xs] (afin x)).
Local Notation Fv := (cval cm Xs x s).

Lemma s_inr : inr card s.
Proof.
move=> v; move: sA; rewrite mem_assigns => /all2_ltP [S H].
case: (ltnP v n) => vn.
  move: (H v); rewrite cm_bgcards size_map size_iota (nth_map 0) ?size_iota // nth_iota //.
  rewrite add0n /bgc => /(_ vn); case: (v \in L) => // h.
  exact: leq_trans h (ltn0Sn _).
by rewrite nth_default // S cm_bgcards size_map size_iota.
Qed.

Lemma ufin_val (v : 'I_n) : nat_of_ord (ufin s v) = nth 0 s v.
Proof. by rewrite /ufin ofl_val // -cm_bgcards. Qed.

Lemma cval_lt a v : (Fv a v < (cv card v).+1)%nat.
Proof. exact: clamp_lt. Qed.

Lemma cval_local a b v : {in pars cm v, forall p, nth 0 a p = nth 0 b p} -> Fv a v = Fv b v.
Proof.
move=> H; have E : restr a (pars cm v) = restr b (pars cm v) by apply/eq_in_map.
by rewrite /cval E.
Qed.

(* The function of v in M_x, on a value list in range, is [cval]. *)
Lemma mech_cval a (v : 'I_n) : inr card a ->
  nat_of_ord (mech Mx v (afin a) (ufin s v)) = Fv a v.
Proof.
move=> ra; rewrite mech_submodel inE /cval.
case: ifP => vX; first by rewrite afin_val.
rewrite mech_cpcm /pmech val_inord_clamp cm_L cm_card.
case: ifP => vL; first by rewrite ufin_val.
rewrite cm_tabv ?ltn_ord // cm_pars ?ltn_ord // /ccards cm_card /restr -parsO_val -map_comp.
congr (clamp _ _ (nth _ _ (mr _ _))); apply: eq_map => p /=.
by rewrite afin_val (clamp_id _ _ (ra p)).
Qed.

Lemma inr_jstep a : inr card (jstep cm Fv a).
Proof.
move=> v; case: (ltnP v n) => vn.
  by rewrite /jstep cm_n (nth_map 0) ?size_iota // nth_iota // add0n; exact: cval_lt.
by rewrite nth_default // /jstep size_map size_iota cm_n.
Qed.

Lemma afin_jstep a : inr card a -> afin (jstep cm Fv a) = step Mx (ufin s) (afin a).
Proof.
move=> ra; apply/ffunP => v; rewrite (stepE Mx (ufin s) (afin a) v); apply: ord_inj.
rewrite afin_val mech_cval // /jstep cm_n (nth_map 0) ?size_iota ?ltn_ord //.
by rewrite nth_iota ?ltn_ord // add0n (clamp_id _ _ (cval_lt _ _)).
Qed.

Lemma afin_iter j :
  inr card (iter j (jstep cm Fv) s)
  /\ afin (iter j (jstep cm Fv) s) = iter j (step Mx (ufin s)) (afin s).
Proof.
elim: j => [|j [ra IH]]; first by split => //; exact: s_inr.
by split; [exact: inr_jstep | rewrite !iterS afin_jstep // IH].
Qed.

Lemma csol_inr : inr card (csol cm Xs x s).
Proof.
rewrite /csol; case: (c_topo cm); last exact: (afin_iter n).1.
move=> v; apply: (one_pass_lt _ (fun v => (cv card v).+1)); [exact: cval_lt | exact: s_inr].
Qed.

(* The computed solution is R3's solution of M_x (SP08 Def. 1; Pearl09 pp. 107-108). *)
Theorem csol_sol : acyclic G -> afin (csol cm Xs x s) = sol Mx (ufin s).
Proof.
move=> AG; have ra := csol_inr; move: ra; rewrite /csol.
case T: (c_topo cm) => ra; last first.
  by rewrite -(iter_step_sol Mx (ufin s) (afin s) AG) -(afin_iter n).2.
have /and4P [U On Oall C] : topo_ok n (c_pl cm) (c_ord cm) by exact: T.
have fixa v : (v < n)%nat -> nth 0 (one_pass Fv (c_ord cm) s) v
                             = Fv (one_pass Fv (c_ord cm) s) v.
  move=> vn; have vo : v \in c_ord cm by apply: (allP Oall); rewrite mem_iota add0n vn.
  apply: (one_pass_fix (fun v => nth [::] (c_pl cm) v) Fv cval_local (c_ord cm) [::] s C U).
  - by apply/allP => w _; rewrite in_nil.
  - by move=> w; rewrite in_nil.
  - by rewrite vo orbT.
apply: (@sol_unique _ _ _ Mx (ufin s) _ AG) => v; apply: ord_inj.
by rewrite mech_cval // afin_val (clamp_id _ _ (ra v)) (fixa v (ltn_ord v)).
Qed.

End Solution.

Lemma s_bg_inr s : s \in assigns (bgcards cm) -> forall v, (nth 0 s v < (bgc v).+1)%nat.
Proof.
rewrite mem_assigns => /all2_ltP [S H] v; case: (ltnP v n) => vn.
  move: (H v); rewrite cm_bgcards size_map size_iota (nth_map 0) ?size_iota // nth_iota //.
  by rewrite add0n => /(_ vn).
by rewrite nth_default // S cm_bgcards size_map size_iota.
Qed.

(* Agreement on W, R3's and the lists'. *)
Lemma agree_fin a w W : inr card a -> all (fun v => (v < n)%nat) W ->
  {in W, forall v, (nth 0 w v < (cv card v).+1)%nat} ->
  agree [set v : 'I_n | nat_of_ord v \in W] (afin a) (afin w) = agreel W a w.
Proof.
move=> ra Wn Win; apply/forall_inP/allP => [H v vW | H v].
  have vn : (v < n)%nat := allP Wn v vW.
  have vin : Ordinal vn \in [set v : 'I_n | nat_of_ord v \in W] by rewrite inE.
  have E := congr1 (@nat_of_ord _) (eqP (H (Ordinal vn) vin)).
  by rewrite !afin_val /= (clamp_id _ _ (ra v)) (clamp_id _ _ (Win v vW)) in E; apply/eqP.
rewrite inE => vW; apply/eqP/ord_inj; rewrite !afin_val.
by rewrite (eqP (H v vW)).
Qed.

(* R3's P(u) is the computed one (SP08 p. 1944). *)
Lemma Pu_fin s : uniq L -> all (fun l => (l < n)%nat) L ->
  all (fun l => law_ok (cv card l).+1 (lawv l)) L -> s \in assigns (bgcards cm) ->
  Pu cpcm (ufin s) = PuF cm (Rops R) s.
Proof.
move=> UL Ln LO sA.
have E (v : 'I_n) : bg_law cpcm v (ufin s v) = blaw v (nth 0 s v).
  by rewrite bg_law_cpcm (ufin_val _ sA).
rewrite /Pu (eq_bigr _ (fun v _ => E v)).
rewrite (prod_ord_iota n (fun v => blaw v (nth 0 s v))) /blaw -big_mkcond -big_filter.
have P : perm_eq [seq v <- iota 0 n | v \in L] L.
  apply: uniq_perm; [exact/filter_uniq/iota_uniq | exact: UL |] => v.
  rewrite mem_filter mem_iota leq0n add0n /=.
  by case vL: (v \in L) => //=; rewrite (allP Ln v vL).
rewrite (perm_big _ P) /PuF fprodR big_map cm_L.
apply: eq_big_seq => l lL; rewrite lawvalR cm_lawr ?(allP Ln l lL) //.
by rewrite /lawR (allP LO l lL).
Qed.

(* The main theorem: the computed P_x(w) is R3's probability under do (Pearl09 eq. (7),
   p. 108; SP08 p. 1944), for every assignment x, and every w in range on W. *)
Theorem px_def_Pdo Xs x W w :
  acyclic G -> uniq L -> all (fun l => (l < n)%nat) L ->
  all (fun l => law_ok (cv card l).+1 (lawv l)) L ->
  all (fun v => (v < n)%nat) W -> {in W, forall v, (nth 0 w v < (cv card v).+1)%nat} ->
  px_def cm (Rops R) Xs x W w
  = Pdo cpcm [set v : 'I_n | nat_of_ord v \in Xs] (afin x)
        [set v : 'I_n | nat_of_ord v \in W] (afin w).
Proof.
move=> AG UL Ln LO Wn Win.
pose Gs s := if agreel W (csol cm Xs x s) w then PuF cm (Rops R) s else 0%R.
have term s : s \in assigns (bgcards cm) ->
    (if agree [set v : 'I_n | nat_of_ord v \in W]
          (sol (submodel cpcm [set v : 'I_n | nat_of_ord v \in Xs] (afin x)) (ufin s)) (afin w)
     then Pu (submodel cpcm [set v : 'I_n | nat_of_ord v \in Xs] (afin x)) (ufin s) else 0%R)
    = Gs s.
  move=> sA; rewrite -(csol_sol _ _ _ sA AG) (agree_fin _ _ _ (csol_inr Xs x s sA) Wn Win).
  by rewrite /Gs -(Pu_fin _ UL Ln LO sA).
transitivity (\sum_(s <- assigns [seq (bgc v).+1 | v <- iota 0 n]) Gs s)%R.
  by rewrite /px_def fsumR big_map big_filter big_mkcond.
rewrite /Pdo /prob [RHS]big_mkcond.
change ((\sum_(s <- assigns [seq (bgc v).+1 | v <- iota 0 n]) Gs s)%R =
  (\sum_(u : {dffun forall v : 'I_n, 'I_(bgc v).+1})
     (if agree [set v : 'I_n | nat_of_ord v \in W]
           (sol (submodel cpcm [set v : 'I_n | nat_of_ord v \in Xs] (afin x)) u) (afin w)
      then Pu (submodel cpcm [set v : 'I_n | nat_of_ord v \in Xs] (afin x)) u else 0))%R).
rewrite -(sum_tolist n bgc Gs); apply: eq_bigr => u _.
by have := term _ (tolist_assigns n bgc u); rewrite /ufin ofl_tolist => <-.
Qed.

End CorpusPCM.
