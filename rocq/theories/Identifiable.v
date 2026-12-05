(* Phase V, unit V5, R4: the positivity of a model's observed law, and the
   identifiability of a causal effect P(y | do(x)) in a graph (Pearl09 Def. 2, SP08
   Def. 2).
   Sources: rocq/SOURCES.md, sections R4.1-R4.3; readings in rocq/DEFINITIONS.md
   (1, 2, 17, 18, 47). *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq path choice.
From mathcomp Require Import fintype fingraph finfun finset bigop ssralg ssrnum.
From PearlRocq Require Import Graph DepFun Model.

Unset Printing Implicit Defensive.

Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(* A value of the finite type A, seen in B along an equality A = B. Two models with the
   same observed value sets are compared through these casts (reading 47). *)
Definition vcast {A B : finType} (e : A = B) (t : A) : B :=
  match e in _ = C return C with erefl => t end.

Section Identifiability.
Context {R : numFieldType} {n : nat} {G : graph n}.

(* The observed law of M is positive: P(v) > 0 for every assignment v to the observed
   vertices. SP08 p. 1962: "we can assume P(v) is positive"; SP08 p. 1967: "we will
   construct the distributions which make up our set of premises to be positive";
   reading 18. An assignment of all vertices is read on the observed ones only
   ([observed_law], reading 41). *)
Definition positive_law (M : pcm R G) : Prop :=
  forall a : assignment M, 0 < observed_law M a.

(* The two models have the same value set at every observed vertex. Pearl09 Def. 2,
   p. 109, compares P(M_1) and P(M_2), which presupposes one domain for both; SP08
   p. 1945: "objects φ, θ are probability distributions derived from the PCM". The value
   sets of the latent vertices and of the background variables are not compared: they
   are details of M_1 and M_2 that "do not matter" (Pearl09 p. 109; readings 2, 47). *)
Definition same_observed_values (M1 M2 : pcm R G) : Prop :=
  forall v, v \in observed G -> value M1 v = value M2 v.

(* An assignment a1 of M1 and an assignment a2 of M2 give the same value to every
   observed vertex, the value sets being identified along E (reading 47). *)
Definition corresp {M1 M2 : pcm R G} (E : same_observed_values M1 M2)
    (a1 : assignment M1) (a2 : assignment M2) : Prop :=
  forall v (h : v \in observed G), vcast (E v h) (a1 v) = a2 v.

End Identifiability.

(* Identifiability of the causal effect of X on Y in the graph G. Pearl09 Def. 2, p. 109:
   "A quantity Q(M) is identifiable, given a set of assumptions A, if for any two models
   M_1 and M_2 that satisfy A, we have P(M_1) = P(M_2) ⇒ Q(M_1) = Q(M_2)" (eq. (10),
   read as in reading 1); SP08 Def. 2, p. 1945: "all models in M which agree on θ will
   also agree on φ" (reading 17); SP06 Def. 2, p. 3: "identifiable from P in G if
   P_x(y|z) is (uniquely) computable from P in any causal model which induces G".
   * A: the models are on G, a DAG ([acyclic G]) whose latent vertices have no parents
     ([latent_exogenous G], reading 12), and their observed laws are positive
     (reading 18); X and Y are sets of observed vertices (reading 14);
   * P(M): the observed law, compared at corresponding assignments (readings 2, 47);
   * Q(M): the interventional law (x, y) ↦ P_x(y) = [Pdo M X x Y y], for every x and y
     (Pearl09 eq. (7), reading 46).
   The probabilities are in the number field R. *)
Definition Identifiable (R : numFieldType) {n : nat} (G : graph n) (X Y : {set 'I_n}) :
    Prop :=
  acyclic G -> latent_exogenous G -> X \subset observed G -> Y \subset observed G ->
  forall (M1 M2 : pcm R G) (E : same_observed_values M1 M2),
    positive_law M1 -> positive_law M2 ->
    (forall a1 a2, corresp E a1 a2 -> observed_law M1 a1 = observed_law M2 a2) ->
    forall (x1 y1 : assignment M1) (x2 y2 : assignment M2),
      corresp E x1 x2 -> corresp E y1 y2 -> Pdo M1 X x1 Y y1 = Pdo M2 X x2 Y y2.

(* A sanity fact: without intervention, the law of all the observed vertices is
   identifiable (it is P itself). *)
Theorem observed_law_identifiable (R : numFieldType) {n : nat} (G : graph n) :
  Identifiable R G set0 (observed G).
Proof.
move=> _ _ _ _ M1 M2 E _ _ Hlaw x1 y1 x2 y2 _ Hy.
by rewrite /Pdo !prob_submodel0; exact: Hlaw y1 y2 Hy.
Qed.
