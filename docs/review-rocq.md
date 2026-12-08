# Review of the Rocq definitions of causal identification theory

*For an outside review (phase V, unit V4). Made from the files in `rocq/` at v4.395: the
code and the source quotes are copied verbatim from `rocq/theories/`, `rocq/SOURCES.md`
and (for item 15) `rocq/CORPUS.md`; the readings are condensed from
`rocq/DEFINITIONS.md`, where each is given in full under its number.*

## 1. Preamble

**What this is.** An independent restatement, in the proof assistant Rocq with the
MathComp library, of the core of Pearl's causal identification theory: graphs and
d-separation, causal models and interventions, identifiability, the back-door and
front-door criteria, and the ID algorithm of Shpitser and Pearl. It was written from the
four papers below only. Every definition carries a comment that cites its source; those
comments are left out of the code quoted here, since the source text is quoted beside it.

**Sources.**
* **Pearl09**: J. Pearl, "Causal inference in statistics: An overview", Statistics
  Surveys 3 (2009) 96–146. https://ftp.cs.ucla.edu/pub/stat_ser/r350.pdf (journal pages).
* **SP08**: I. Shpitser, J. Pearl, "Complete identification methods for the causal
  hierarchy", JMLR 9 (2008) 1941–1979.
  https://jmlr.org/papers/volume9/shpitser08a/shpitser08a.pdf (journal pages).
* **SP06**: I. Shpitser, J. Pearl, "Identification of conditional interventional
  distributions", UAI 2006. https://arxiv.org/pdf/1206.6876 (PDF pages 1–8).
* **RERS**: T. S. Richardson, R. J. Evans, J. M. Robins, I. Shpitser, "Nested Markov
  properties for acyclic directed mixed graphs", Annals of Statistics 51 (2023).
  https://arxiv.org/pdf/1701.06686v6 (pages as printed in arXiv v6, 334–371; "Suppl. p. k"
  is page k of the supplement in the same file).

Quotes are verbatim; "[...]" is an omission made in the source pack, "…" one made here,
"[sic]" marks a printed text read as a misprint (see the readings). Subscripts are written
`_{...}`, X̄ is "incoming arrows to X removed".

**Notation used by the code.**
* `'I_n`: the finite type {0, ..., n−1} (the vertices). `nat`: natural numbers;
  `seq T`: finite lists; `[:: a; b]` a list; `[seq f x | x <- s]` map;
  `[seq x <- s | P x]` filter; `nth d s i` the i-th element (d if out of range);
  `x \in s` membership; `uniq s` no repetition; `last x s` the last element of `x :: s`.
* `{set T}`: finite sets of a finite type; `[set x | P x]`, `[set x in s]`, `[set a]`,
  `set0`, `setT`; `A :&: B`, `A :|: B`, `~: A` (complement), `A :\: B`, `A \subset B`.
* `rel T`: a Boolean relation `T -> T -> bool`. `path r x s`: each consecutive pair of
  `x :: s` is in r. `connect r a b`: b is reachable from a along r (reflexive-transitive
  closure). `iter k f x`: f applied k times.
* `has P s` / `all P s`: some / every element of s satisfies P. `[&& a, b & c]`,
  `[|| a, b | c]`: Boolean conjunction / disjunction; `~~` negation; `a ==> b` implication;
  `[/\ A, B & C]`: conjunction of propositions; `[exists a in A, P a]`, `[forall i in W, P i]`.
* `{dffun forall v : I, T v}`: dependent finite functions (an assignment of a value of type
  `T v` to each v); `finfun f` builds one. `#|T|`: the cardinality of a finite type.
* `R : numFieldType`: an arbitrary ordered number field of MathComp (the rationals, the
  reals, ...). `\sum_(i | P i) F i`, `\prod_(i | P i) F i`: finite sums and products;
  `k%:R` the natural number k in R; `x / 0 = 0` in MathComp.
* `p.1`, `p.2`: the components of a pair; `(a, b, c)` is `((a, b), c)`.
* `Section S. Variable x : T. ... End S.` (also `Context`, `Hypothesis`): inside a
  section the variables are parameters; at its end every definition and theorem is
  generalized over the variables it uses. `Implicit Types` only fixes the types of names.

**Readings.** Where a sentence of the sources admits more than one reading, the reading
taken is recorded under a number (the numbering of the project's full list, with gaps:
only the readings bearing on an item are given, condensed to their substance).

**Not in scope.** The proofs (checked by Rocq; the main theorems are audited to depend on
no axiom); the internals of the checker that compares this formalization with a
corpus of test cases (fast computations proved equal to the definitions shown here);
conditional identification (IDC), hedges, and the rest of SP08.

## 2. Instructions to the reviewer

For each numbered item in section 3, answer:

* (a) Does the Rocq text state what the quoted source text states?
* (b) Is each reading taken (the paragraphs "Readings") defensible? If there is a better
  reading, name it.

Flag anything that would make a theorem below say something other than what the sources
mean (a definition too weak or too strong, a vacuous hypothesis, a quantifier in the wrong
place). Quote the line of code or the source sentence each point is about.

**Answer format.** A list keyed by item number (1, 2, ...), each marked **agree**,
**doubt** or **disagree**, with one short reason and the quoted line. Then a list of the
most serious issues, most serious first.

## 3. The items

### Item 1. Graphs, acyclicity, parents and children, ancestors and descendants
**Source.**
* RERS, Suppl. p. 1 (Section A.1): "A directed graph G(V) is similar but the edge set
  consists of ordered pairs: E ⊆ {(a, b) ∈ V × V : a ≠ b}; if (a, b) ∈ E we write a → b. A
  directed acyclic graph (DAG) is subject to the restriction that there are no directed
  cycles v → ··· → v."
* RERS, Suppl. p. 2 (Section A.1): "A directed cycle is a path of the form v → ··· → w
  along with an edge w → v."
* Pearl09, p. 110: "… the graph is acyclic (i.e., containing no directed cycles) …"
* Pearl09, p. 105: "For example, an arrow X → Y designates X as a parent of Y and Y as a
  child of X."
* RERS, Suppl. pp. 1–2 (Section A.1): "A vertex a is said to be an ancestor of a vertex d
  if either there is a directed path a →···→ d from a to d, or a = d; similarly d is said to
  be a descendant of a. If this is not the case we say that d is a non-descendant of a."
* RERS, Suppl. p. 2 (Section A.1): "We apply these definitions disjunctively to sets, e.g.
  an_G(A) = ⋃_{a∈A} an_G(a). …"
* RERS, p. 344 (Section 2.1): "By convention, every vertex is its own ancestor and
  descendant, so an_G(a) ∩ de_G(a) = {a}."
* SP08, p. 1947: "We will call the set {X ∈ G | De(X)_G = ∅} the root set of G."
* RERS, p. 344 (Section 2.1): "Given a DAG G with vertex set V ∪̇ L where L is the set of
  latent variables, …"

**Rocq** (`Graph.v`).
```coq
Record graph (n : nat) := Graph { edge : rel 'I_n; latent : {set 'I_n} }.
Context {n : nat}.
Implicit Types (G : graph n) (A : {set 'I_n}).
Definition observed G : {set 'I_n} := ~: latent G.
Definition adjacent G (u v : 'I_n) : bool := edge G u v || edge G v u.
Definition pa G (v : 'I_n) : {set 'I_n} := [set u | edge G u v].
Definition ch G (v : 'I_n) : {set 'I_n} := [set w | edge G v w].
Definition directed_path G (a d : 'I_n) (p : seq 'I_n) : bool :=
  [&& p != [::], path (edge G) a p, uniq (a :: p) & last a p == d].
Definition ancestor G (a d : 'I_n) : bool := connect (edge G) a d.
Definition an G (v : 'I_n) : {set 'I_n} := [set a | ancestor G a v].
Definition de G (v : 'I_n) : {set 'I_n} := [set d | ancestor G v d].
Definition an_set G A : {set 'I_n} := [set u | [exists a in A, ancestor G u a]].
Definition de_set G A : {set 'I_n} := [set u | [exists a in A, ancestor G a u]].
Definition acyclic G : Prop :=
  forall v p, ~~ [&& path (edge G) v p, uniq (v :: p) & edge G (last v p) v].
```

**Readings.**
* 36: a graph is an edge relation on 'I_n with a set of latent vertices; paths, ancestors
  and d-separation run over all vertices, latent ones included (RERS Suppl. p. 3).
  Acyclicity is a hypothesis of the theorems that need it.
* 3: Ancestors and descendants are reflexive everywhere (RERS p. 344). SP08's root set
  {X | De(X)_G = ∅} would then always be empty; it is read as "the vertices without
  children". Why: SP08's line 2 of ID and its Def. 4 need reflexive An and De.

**Theorems.**
```coq
Lemma ancestorP G a d :
  reflect (a = d \/ exists p, directed_path G a d p) (ancestor G a d).
```

### Item 2. Paths, colliders, blocking, d-separation
**Source.**
* Pearl09, p. 105: "A “path” is any consecutive sequence of edges, solid or dashed."
* SP08, p. 1945: "By a path we mean a sequence of distinct nodes where each node is
  connected to the next in the sequence by an edge."
* RERS, Suppl. p. 1 (Section A.1): "A path in any of our graphs G is a sequence of
  distinct, adjacent edges, of any type or orientation, between distinct vertices. …"
* RERS, Suppl. p. 2 (Section A.2): "A non-endpoint vertex z on a path is a collider on the
  path if the edges preceding and succeeding z on the path both have an arrowhead at z,
  i.e. → z ←, ↔ z ↔, ↔ z ←, → z ↔. A non-endpoint vertex z on a path which is not a
  collider is a non-collider on the path, i.e. ← z →, ← z ←, → z →, ↔ z →, ← z ↔."
* Pearl09, p. 106, Definition 1 (d-separation): "A set S of nodes is said to block a path
  p if either (i) p contains at least one arrow-emitting node that is in S, or (ii) p
  contains at least one collision node that is outside S and has no descendant in S. If S
  blocks *all* paths from X to Y, it is said to “d-separate X and Y,” and then, X and Y are
  independent given S, written X⊥⊥Y|S."
* SP08, p. 1945, Definition 4 (d-separation): "A path p in G is said to be d-separated by
  a set Z if and only if either
  1 p contains one of the following three patterns of edges: I → M → J, I ↔ M → J, or
  I ← M → J, such that M ∈ Z, or
  2 p contains one of the following three patterns of edges: I → M ← J, I ↔ M ← J,
  I ↔ M ↔ J, such that De(M)_G ∩ Z = ∅.
  Two sets X, Y are said to be d-separated given Z in G if all paths from X to Y in G are
  d-separated by Z. Paths or sets which are not d-separated are said to be d-connected."
* RERS, Suppl. pp. 2–3 (Section A.2): "… Sets A and B are said to be m-separated given C,
  if for all a, b, with a ∈ A and b ∈ B, a and b are m-separated given C. …"

**Rocq** (`DSep.v`).
```coq
Record node (n : nat) :=
  Node { arrowhead_before : bool; node_vertex : 'I_n; arrowhead_after : bool }.
Context {n : nat}.
Implicit Types (G : graph n) (S X Y : {set 'I_n}) (p : seq (bool * 'I_n)).
Fixpoint steps_ok G (u : 'I_n) p : bool :=
  if p is (d, v) :: p' then (if d then edge G u v else edge G v u) && steps_ok G v p'
  else true.
Definition simple_path G (x y : 'I_n) p : bool :=
  [&& p != [::], steps_ok G x p, uniq (x :: map snd p) & last x (map snd p) == y].
Fixpoint interior p : seq (node n) :=
  if p is (d1, v) :: p' then
    (if p' is (d2, _) :: _ then Node d1 v (~~ d2) :: interior p' else [::])
  else [::].
Definition collider (t : node n) : bool := arrowhead_before t && arrowhead_after t.
Definition blocks G S p : bool :=
  has (fun t => ~~ collider t && (node_vertex t \in S)) (interior p)
  || has (fun t => [&& collider t, node_vertex t \notin S
                     & de G (node_vertex t) :&: S == set0]) (interior p).
Definition dsep_vertices G (x y : 'I_n) S : Prop :=
  forall p, simple_path G x y p -> blocks G S p.
Definition dsep G X Y S : Prop :=
  forall x y, x \in X -> y \in Y -> dsep_vertices G x y S.
Definition dconnected G X Y S : Prop := ~ dsep G X Y S.
```

**Readings.**
* 5 (owner's decision): paths are simple: pairwise distinct vertices, at least one edge,
  distinct endpoints (SP08 p. 1945, RERS), although Pearl09 p. 105 allows repeated
  vertices.
* 37: a path records the direction of each edge (a step (d, v)), as RERS asks ("a
  sequence of edges rather than vertices"); in an acyclic graph the direction is fixed by
  the two vertices.
* 6: "arrow-emitting node" counts only interior vertices that are not colliders; an
  endpoint never blocks. Why: SP08 Def. 4 and SP06 Def. 1 put M in the middle; RERS
  defines (non-)colliders as non-endpoint vertices.
* 4: a collider M blocks iff no descendant of M, M itself included, is in S (SP08's
  De(M)_G ∩ Z = ∅ with reflexive De); Pearl09's two conditions say the same.
* 7: SP08 Def. 4's patterns are read up to reversal of the path.
* 8: for sets, every path between a vertex of X and a vertex of Y is blocked (it may pass
  through other vertices of X, Y); results and test cases take X, Y, Z pairwise disjoint.
* 38: the d-connection theorems hold in every graph containing the pattern; the
  d-separation ones in acyclic graphs where a's only neighbour is b and b's are a and c.

**Theorems.**
```coq
Theorem adjacent_dconnected G X Y S a b :
  acyclic G -> adjacent G a b -> a \in X -> b \in Y -> dconnected G X Y S.
Theorem chain_dconnected G S a b c :
  uniq [:: a; b; c] -> edge G a b -> edge G b c -> b \notin S ->
  dconnected G [set a] [set c] S.
Theorem chain_dsep G a b c :
  acyclic G -> edge G a b -> edge G b c ->
  (forall v, adjacent G a v = (v == b)) ->
  (forall v, adjacent G b v = (v == a) || (v == c)) ->
  dsep G [set a] [set c] [set b].
Theorem fork_dconnected G S a b c :
  uniq [:: a; b; c] -> edge G b a -> edge G b c -> b \notin S ->
  dconnected G [set a] [set c] S.
Theorem fork_dsep G a b c :
  acyclic G -> edge G b a -> edge G b c ->
  (forall v, adjacent G a v = (v == b)) ->
  (forall v, adjacent G b v = (v == a) || (v == c)) ->
  dsep G [set a] [set c] [set b].
Theorem collider_dsep G a b c :
  acyclic G -> edge G a b -> edge G c b ->
  (forall v, adjacent G a v = (v == b)) ->
  (forall v, adjacent G b v = (v == a) || (v == c)) ->
  dsep G [set a] [set c] set0.
Theorem collider_dconnected G S a b c z :
  uniq [:: a; b; c] -> edge G a b -> edge G c b -> z \in S -> ancestor G b z ->
  dconnected G [set a] [set c] S.
Corollary collider_dconnected_given_b G a b c :
  uniq [:: a; b; c] -> edge G a b -> edge G c b -> dconnected G [set a] [set c] [set b].
Corollary collider_dconnected_given_child G a b c d :
  uniq [:: a; b; c] -> edge G a b -> edge G c b -> edge G b d ->
  dconnected G [set a] [set c] [set d].
```

### Item 3. The probabilistic causal model on a graph
**Source.**
* SP08, p. 1943, Definition 1: "A probabilistic causal model (PCM) is a tuple
  M = ⟨U, V, F, P(u)⟩, where
  • U is a set of background or exogenous variables, which cannot be observed or
  experimented on, but which affect the rest of the model.
  • V is a set {V_1, ..., V_n} of observable or endogenous variables. These variables are
  functionally dependent on some subset of U ∪ V.
  • F is a set of functions {f_1, ..., f_n} such that each f_i is a mapping from a subset
  of U ∪ V \ {V_i} to V_i, and such that ⋃F is a function from U to V.
  • P(u) is a joint probability distribution over U."
* SP08, p. 1944: "… This distribution, together with the mechanisms in F, induces a
  distribution P(v) over the observable domain."
* SP08, p. 1944: "… Each observable variable V_i ∈ V corresponds to a vertex in the graph.
  Any two variables V_i ∈ U ∪ V, V_j ∈ V such that V_i appears in the description of f_j
  are connected by a directed arrow from V_i to V_j. [...]"
* SP06, p. 3: "The induced graph G of a causal model M contains a node for every element
  in V, a directed edge between nodes X and Y if f_Y possibly uses the values of X directly
  to determine the value of Y, and a bidirected edge between nodes X and Y if f_X and f_Y
  both possibly use the value of some variable in U to determine their respective values.
  …"
* Pearl09, p. 107 (eq. (5)): "z = f_Z(u_Z), x = f_X(z, u_X), y = f_Y(x, u_Y) (5) where
  U_Z, U_X and U_Y are assumed to be jointly independent but, otherwise, arbitrarily
  distributed. …"

**Rocq** (`Model.v`).
```coq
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
Notation assignment M := {dffun forall v : ordinal _, value M v}.
Notation background M := {dffun forall v : ordinal _, bg M v}.
Context {R : numFieldType} {n : nat} {G : graph n}.
Implicit Types (M : pcm R G) (W X Y Z : {set 'I_n}).
Definition Pu M (u : background M) : R := \prod_v bg_law M v (u v).
Definition default_assignment M : assignment M :=
  finfun (fun v => default_of (value_inhabited M v)).
Definition step M (u : background M) (a : assignment M) : assignment M :=
  finfun (fun v => mech M v a (u v)).
Definition sol M (u : background M) : assignment M :=
  iter n (step M u) (default_assignment M).
```

`default_of H` is some element of the nonempty finite type (its choice does not matter:
see `sol_unique`).

**Readings.**
* 40: every vertex, latent or observed, has a finite nonempty value set and a private
  background variable u_v with its own law, all independent; f_v reads the parents and
  u_v. A parentless latent vertex is then a background variable with the image law. Why:
  one kind of vertex makes eq. (15) uniform over V ∪ L (SP06 p. 3, "Pa*").
* 10: "appears in the description of f_j" is read as "f_j may depend on V_i": each f_v
  reads only the parents of v (and u_v), not necessarily all. Why: SP06 p. 3 ("possibly
  uses"), Pearl09 p. 105 ("the possibility of causal connection"), SP08's M² (p. 1967).
* 9: "⋃F is a function from U to V" means one solution for every u; guaranteed by
  acyclicity (SP08 p. 1944), not a separate hypothesis. Value sets are finite (owner's
  decision; SP08 does not say).
* 42: the function from U to V is n rounds of the equations from an arbitrary start; for
  acyclic G it is the unique solution (theorems below).

**Theorems.**
```coq
Theorem sol_eq M u v : acyclic G -> sol M u v = mech M v (sol M u) (u v).
Theorem sol_unique {M} {u : background M} {a : assignment M} : acyclic G ->
  (forall v, a v = mech M v a (u v)) -> a = sol M u.
Theorem sol_local M (u u' : background M) v : acyclic G ->
  (forall w, w \in an G v -> u w = u' w) -> sol M u v = sol M u' v.
```

### Item 4. Semi-Markovian assumptions, hidden-variable DAG, latent vertices
**Source.**
* SP08, p. 1944: "Furthermore, we make two additional assumptions in this paper. The first
  is that P(u) = ∏_{u_i∈u} P(u_i), and each U_i ∈ U is used in at most two functions in
  F.¹ The second is that all induced graphs must be acyclic. Models in which these two
  assumptions hold are called recursive semi-Markovian."
* SP08, p. 1944, footnote 1: "Our results are generalizable to other P(u) distributions
  which may not have such a simple form, but which can be represented by a set of
  bidirected arcs … However, the exact conditions under which this graphical
  representation is valid are beyond the scope of this paper."
* SP08, p. 1946: "Note that it's easy to rephrase the above theorem in terms of ordinary
  directed acyclic graphs, since each semi-Markovian graph is really an abbreviation where
  each bidirected arc stands for two directed arcs emanating from a hidden common cause."
* RERS, p. 344 (Section 2.1): "Given a DAG G with vertex set V ∪̇ L where L is the set of
  latent variables, we associate with it a mixed graph, denoted G(V), via the standard
  operation of latent projection σ_L … The latent projection G(V) = σ_L(G(V ∪̇ L))
  represents the set of d-separation relations holding among the variables in V in G."

**Rocq** (`Model.v`).
```coq
Context {n : nat}.
Implicit Types (G : graph n).
Definition latent_exogenous G : bool := [forall l in latent G, pa G l == set0].
```

How the graph relates to SP08's U: the latent vertices, which have no parents, are SP08's
shared background variables U, each with its own law, mutually independent; the observed
vertices are SP08's V; each observed vertex also has a private background variable that
is not a vertex (Pearl09's error terms, "not shown explicitly", pp. 112, 114). A latent
vertex with children a and b is SP08's arc a ↔ b; with more children it stands for the
arcs between each pair (RERS Suppl. p. 3, Def. A.2 (ii)).

**Readings.**
* 11: background variables are mutually independent, and a shared one (a latent vertex)
  may have any number of children, not "at most two". Why: SP08 footnote 1; RERS shows
  that only the latent projection matters (p. 365, Corollary 49).
* 12: latent vertices have no parents (RERS allows parents), so that they are exactly
  SP08's U, and the projection is simple; every mixed graph is the projection of such a
  DAG (one latent vertex per arc). This keeps SP08 Def. 1 as the model.
* 27: the RERS sentence is cited at printed p. 344 of arXiv v6 (the brief said p. 343).

**Theorems.**
```coq
Lemma latent_background M l (a b : assignment M) e :
  latent_exogenous G -> l \in latent G -> mech M l a e = mech M l b e.
```

### Item 5. The probability of an event, the observed law, conditional probability
**Source.**
* SP08, p. 1944: "Consider a conjunction of events γ = y¹_{x¹} ∧ ... ∧ y^k_{x^k}. If all
  the subscripts x^i are the same and equal to x, γ is simply a set of assignments of values
  to variables in M_x, and P(γ) = P_x(y¹, ..., y^k). [...] Formally,
  P(γ) = ∑_{u | u ⊨ γ} P(u), where u ⊨ γ is taken to mean that each variable assignment in
  γ holds true in the corresponding submodel of M when the exogenous variables U assume
  values u."
* SP08, p. 1953: "We close this section by considering identification of conditional
  effects of the form P(y|do(x), z) which are defined to be equal to
  P(y, z|do(x))/P(z|do(x))."
* SP06, p. 3: "Finally, because P_x(y|z) = P_x(y, z)/P_x(z), we must make sure that
  P_x(z) > 0."

**Rocq** (`DepFun.v`, two sections; `Model.v`, in the section of item 3).
```coq
Context {I : finType} {T : I -> finType}.
Implicit Types (f : {dffun forall i : I, T i}).
Definition upd f (i0 : I) (t : T i0) : {dffun forall i : I, T i} :=
  finfun (fun i => if i0 =P i is ReflectT e then ecast j (T j) e t else f i).
Context {I : finType} {T : I -> finType}.
Implicit Types (W : {set I}) (a b c : {dffun forall i : I, T i}).
Definition agree W a b : bool := [forall i in W, a i == b i].
Definition prob M W (w : assignment M) : R :=
  \sum_(u : background M | agree W (sol M u) w) Pu M u.
Definition joint M (a : assignment M) : R := prob M setT a.
Definition observed_law M (a : assignment M) : R := prob M (observed G) a.
Definition cond M Y Z (a : assignment M) : R := prob M (Y :|: Z) a / prob M Z a.
```

**Readings.**
* 13: P_x(w) is the sum of P(u) over the background assignments u at which the solution of
  M_x takes the values w on W; P(u) is the product of the laws of all background variables.
* 41 (a representation): a value assignment to a set W is an assignment of all vertices of
  which only the values on W are read; y and z in P(y, z), P(y | z) are read off one
  assignment. A sum over the values of a set D is a sum over the assignments that agree
  with a fixed one outside D.
* 15: q / 0 = 0 (MathComp); the results use `cond` only where the denominator is
  positive (SP06 p. 3).

**Theorems.**
```coq
Lemma prob_agree M W (w w' : assignment M) : agree W w w' -> prob M W w = prob M W w'.
Theorem prob_marginal M W (w : assignment M) :
  prob M W w = \sum_(a : assignment M | agree W a w) joint M a.
Theorem joint_sum1 M : \sum_(a : assignment M) joint M a = 1.
```

### Item 6. The submodel M_x, do(x), P_x(y), conditional interventional distributions
**Source.**
* SP08, p. 1944: "… An intervention do(x) applied to a model M results in a submodel M_x.
  [...] … their interventional distribution, denoted by P(y|do(x)) or P_x(y) will be used
  to define the effect of x on Y. …"
* SP08, p. 1947: "We note that in a given submodel M_x, the mechanisms determining X no
  longer make use of the parents of X to determine their values, but instead set them
  independently to constant values x. This means that the induced graph of M_x derived
  from a model M inducing graph G can be obtained from G by removing all arrows incoming to
  X, in other words M_x induces G_{X̄}."
* SP06, p. 3: "Each action do(x) on a causal model M produces a new model
  M_x = ⟨U, V, F_x, P(U)⟩, where F_x, is obtained by replacing f_X ∈ F for every X ∈ X with
  a new function that outputs a constant value x given by do(x)."
* Pearl09, pp. 107–108: "This is done through a mathematical operator called do(x) which
  simulates physical interventions by deleting certain functions from the model, replacing
  them by a constant X = x, while keeping the rest of the model unchanged. …"
* Pearl09, p. 108, eq. (7): "In general, we can formally define the post-intervention
  distribution by the equation:
  P_M(y|do(x)) ≜ P_{M_x}(y)   (7)
  In words: In the framework of model M, the post-intervention distribution of outcome Y is
  defined as the probability that model M_x assigns to each outcome level Y = y."

**Rocq** (`Model.v`, same section as item 3).
```coq
Definition do_mech M X (x : assignment M) v (a : assignment M) (e : bg M v) : value M v :=
  if v \in X then x v else mech M v a e.
Definition submodel M X (x : assignment M) : pcm R G :=
  PCM (value M) (value_inhabited M) (bg M) (bg_law M) (bg_law_ge0 M) (bg_law_sum1 M)
    (do_mech M X x) (do_mech_local M X x).
Definition Pdo M X (x : assignment M) Y (y : assignment M) : R :=
  prob (submodel M X x) Y y.
Definition Pdo_cond M X (x : assignment M) Y Z (a : assignment M) : R :=
  cond (submodel M X x) Y Z a.
```

`do_mech_local` is the proof that `do_mech` still reads only the parents.

**Readings.**
* 14: M_x replaces the function of every vertex in X by the constant from x and leaves
  everything else unchanged; X is a set of observed vertices (a hypothesis of the results
  that need it).
* 44: M_x is a model on the same graph G (its functions for X read no parent, which a model
  on G may do, reading 10); the values of x outside X are not read.
* 46: `Pdo M X x Y y` is the probability in M_x of Y = y, x and y being assignments read
  on X and on Y only. It is a definition, as in Pearl09 eq. (7).

**Theorems.**
```coq
Theorem prob_submodel0 M (x : assignment M) W (w : assignment M) :
  prob (submodel M set0 x) W w = prob M W w.
Theorem prob_submodel_in M X (x : assignment M) : prob (submodel M X x) X x = 1.
```

### Item 7. Factorization (Pearl09 eq. (15)) and truncated factorization (eq. (17))
**Source.**
* Pearl09, p. 110, Theorem 1 (The Causal Markov Condition): "Any distribution generated by
  a Markovian model M can be factorized as:
  P(v_1, v_2, ..., v_n) = ∏_i P(v_i|pa_i)   (15)
  where V_1, V_2, ..., V_n are the endogenous variables in M, and pa_i are (values of) the
  endogenous “parents” of V_i in the causal diagram associated with M."
* SP08, pp. 1945–1946: "… In other words, P(v, u) = ∏_i P(x_i|pa(x_i)_G)."
* SP06, p. 3: "In any causal model there is a relationship between its induced graph G and
  P, where P(x_1, ..., x_n) = ∏_i P(x_i|pa*(X_i)_G), and Pa*(.)_G also includes unobservable
  parents [Pearl, 2000]."
* Pearl09, p. 111, Corollary 1 (Truncated factorization): "For any Markovian model, the
  distribution generated by an intervention do(X = x_0) on a set X of endogenous variables
  is given by the truncated factorization
  P(v_1, v_2, ..., v_k|do(x_0)) = ∏_{i|V_i∉X} P(v_i|pa_i) |_{x=x_0}   (17)
  where P(v_i|pa_i) are the pre-intervention conditional probabilities."
* RERS, p. 364, eq. (29): "… p(x_{V\A} | do_G(x_A)) ≡ ∏_{v∈V\A} p(x_v | x_{pa_G(v)}). (29)
  This is known as the g-formula, truncated factorization or manipulated distribution."

**Rocq** (`Model.v`).
```coq
Definition kernel M v (a : assignment M) : R :=
  \sum_(e : bg M v | mech M v a e == a v) bg_law M v e.
```

**Readings.**
* 16: Pearl09 states (15) and (17) for Markovian models with conditional probabilities.
  They are stated here for the hidden-variable DAG, latent vertices included (SP08
  p. 1946; SP06 p. 3), with the private backgrounds summed out; the factor of v_i is the
  kernel of its mechanism, equal to P(v_i | pa_i) wherever P(pa_i) > 0.
* 43: the kernel is defined for every pa_i, also where P(pa_i) = 0 and the conditional
  probability is undefined.
* 45: (17) is: the joint law of M_x at a is the product of the kernels of M outside X if a
  agrees with x on X, and 0 otherwise ("|_{x=x_0}": parent values in X are those of x).

**Theorems** (`Factorization.v`).
```coq
Theorem factorization M (a : assignment M) : acyclic G ->
  joint M a = \prod_v kernel M v a.
Theorem prob_parents_kernel M v (a : assignment M) : acyclic G ->
  prob M ([set v] :|: pa G v) a = kernel M v a * prob M (pa G v) a.
Theorem kernel_cond M v (a : assignment M) : acyclic G -> prob M (pa G v) a != 0 ->
  kernel M v a = cond M [set v] (pa G v) a.
Theorem truncated_factorization M X (x a : assignment M) : acyclic G ->
  joint (submodel M X x) a
    = if agree X a x then \prod_(v | v \notin X) kernel M v a else 0.
```

### Item 8. Positivity and identifiability
**Source.**
* Pearl09, p. 109, Definition 2 (Identifiability (Pearl, 2000a, p. 77)): "A quantity Q(M)
  is identifiable, given a set of assumptions A, if for any two models M_1 and M_2 that
  satisfy A, we have
  P(M_1) = P(M_1) [sic] ⇒ Q(M_1) = Q(M_2)   (10)
  In words, the details of M_1 and M_2 do not matter; what matters is that the assumptions
  in A (e.g., those encoded in the diagram) would constrain the variability of those
  details in such a way that equality of P's would entail equality of Q's. When this
  happens, Q depends on P only, and should therefore be expressible in terms of the
  parameters of P."
* SP08, p. 1945, Definition 2 (identifiability): "Consider a class of models M with a
  description T, and objects φ and θ computable from each model. We say that φ is
  θ-identified in T if φ is uniquely computable from θ in any M ∈ M. In this case all models
  in M which agree on θ will also agree on φ. …"
* SP08, p. 1945, Corollary 3: "Let T be a description of a class of models M. Assume there
  exist M¹, M² ∈ M that share objects θ, while φ in M¹ is different from φ in M². Then
  T, θ ⊬_id φ."
* SP08, p. 1945: "In our context, the objects φ, θ are probability distributions derived
  from the PCM … Since we chose causal graphs as a language for specifying assumptions, T
  corresponds to a given graph."
* SP06, p. 3, Definition 2 (Causal Effect Identifiability): "The causal effect of an
  action do(x) on a set of variables Y in a given context z such that Y, X, Z are disjoint
  is said to be identifiable from P in G if P_x(y|z) is (uniquely) computable from P in any
  causal model which induces G."
* SP08, p. 1962: "… since we can assume P(v) is positive. …"
* SP08, p. 1967 (Appendix A): "In the proofs presented here, we will construct the
  distributions which make up our set of premises to be positive. …"
* SP06, pp. 2–3: "Sometimes it is assumed P(V) is a positive distribution. In this paper
  we do not make this assumption. …"

**Rocq** (`Identifiable.v`).
```coq
Definition vcast {A B : finType} (e : A = B) (t : A) : B :=
  match e in _ = C return C with erefl => t end.
Context {R : numFieldType} {n : nat} {G : graph n}.
Definition positive_law (M : pcm R G) : Prop :=
  forall a : assignment M, 0 < observed_law M a.
Definition same_observed_values (M1 M2 : pcm R G) : Prop :=
  forall v, v \in observed G -> value M1 v = value M2 v.
Definition corresp {M1 M2 : pcm R G} (E : same_observed_values M1 M2)
    (a1 : assignment M1) (a2 : assignment M2) : Prop :=
  forall v (h : v \in observed G), vcast (E v h) (a1 v) = a2 v.
Definition Identifiable (R : numFieldType) {n : nat} (G : graph n) (X Y : {set 'I_n}) :
    Prop :=
  acyclic G -> latent_exogenous G -> X \subset observed G -> Y \subset observed G ->
  forall (M1 M2 : pcm R G) (E : same_observed_values M1 M2),
    positive_law M1 -> positive_law M2 ->
    (forall a1 a2, corresp E a1 a2 -> observed_law M1 a1 = observed_law M2 a2) ->
    forall (x1 y1 : assignment M1) (x2 y2 : assignment M2),
      corresp E x1 x2 -> corresp E y1 y2 -> Pdo M1 X x1 Y y1 = Pdo M2 X x2 Y y2.
```

**Readings.**
* 1: "P(M_1) = P(M_1)" in eq. (10) is read as an apparent misprint for P(M_1) = P(M_2).
  Why: the next sentence ("equality of P's would entail equality of Q's") and SP08 Def. 2.
* 2: A = models on G (acyclic, latent vertices parentless) with positive observed law;
  X, Y observed, not required disjoint. P(M) = the observed law; Q(M) = (x, y) ↦ P_x(y).
  Same observed value sets; latent and background value sets may differ ("the details of
  M_1 and M_2 do not matter").
* 17: "uniquely computable" is read as the agreement form of the same definition, without
  a computability requirement.
* 18 (owner's decision): only models with P(v) > 0 for every v count (SP08 pp. 1962,
  1967); P_x(y) itself needs no positivity.
* 47 (a representation): equal observed value sets are a family E of type equalities;
  laws are compared at assignments corresponding along E (`vcast`, a bijection), and
  `Identifiable` quantifies over E.

**Theorems.**
```coq
Theorem observed_law_identifiable (R : numFieldType) {n : nat} (G : graph n) :
  Identifiable R G set0 (observed G).
```

### Item 9. The bow graph: P(y | do(x)) is not identifiable
**Source.**
* SP08, p. 1949: "The simplest such graph, known as the bow arc graph due to its shape, is
  shown in Fig. 1 (a). [...] a simple argument shows that P(y|do(x)) is not identifiable in
  the bow arc graph.
  Theorem 10 P(v), G ⊬_id P(y|do(x)) in G shown in Fig. 1 (a)."
* SP08, p. 1967, proof of Theorem 10: "We construct two causal models M¹ and M² such that
  P¹(X, Y) = P²(X, Y), and P¹_x(Y) ≠ P²_x(Y). The two models agree on the following: all 3
  variables are boolean, U is a fair coin, and f_X(u) = u. Let ⊕ denote the exclusive or
  (XOR) function. Then the value of Y is determined by the function u ⊕ x in M¹, while Y
  is set to 0 in M². Then P¹(Y = 0) = P²(Y = 0) = 1, P¹(X = 0) = P²(X = 0) = 0.5.
  Therefore, P¹(X, Y) = P²(X, Y), while P²_x(Y = 0) = 1 ≠ P¹_x(Y = 0) = 0.5. Note that while
  P is non-positive, it is straightforward to modify the proof for the positive case by
  letting f_Y functions in both models return 1 half the time, and the values outlined
  above half the time."

**Rocq** (`Bow.v`).
```coq
Definition vU : 'I_3 := @Ordinal 3 0 isT.
Definition vX : 'I_3 := @Ordinal 3 1 isT.
Definition vY : 'I_3 := @Ordinal 3 2 isT.
Definition bow_edge (a b : 'I_3) : bool :=
  ((nat_of_ord a == 0%N) && (nat_of_ord b != 0%N))
  || ((nat_of_ord a == 1%N) && (1 < b)%N).
Definition bow : graph 3 := Graph bow_edge [set vU].
Definition bow_mech (k : bool) (v : 'I_3) (a : {ffun 'I_3 -> bool}) (e : bool) : bool :=
  match nat_of_ord v with
  | 0 => e
  | 1 => a vU
  | _ => e || k && (a vU (+) a vX)
  end.
Variable R : numFieldType.
Definition half : R := (2%:R)^-1.
Definition bow_model (k : bool) : pcm R bow :=
  PCM (fun _ => (bool : finType)) (fun _ => bool_card_gt0)
      (fun _ => (bool : finType)) (fun _ _ => half) (fun _ _ => half_ge0)
      (fun _ => half_sum1) (bow_mech k) (bow_mech_local k).
```

**Readings.**
* 48: the bow is the hidden-variable DAG on 'I_3 with U = 0 latent, X = 1, Y = 2 and the
  edges U → X, U → Y, X → Y; the U of the proof is the latent vertex, whose value is its
  own fair coin.
* 19: "return 1 half the time" is read as: Y gets a private fair coin c and
  Y = c ∨ (U ⊕ X) in M¹, Y = c in M². Every background is a fair coin, f_X ignores its
  own. Then X = U, P(X, Y) = 1/4 for all four pairs in both models, while P_x(Y = 0) is
  1/4 in M¹ and 1/2 in M².

**Theorems.**
```coq
Theorem bow_acyclic : acyclic bow.
Theorem bow_latent_exogenous : latent_exogenous bow.
Theorem bow_same_observed_law (a : assignment (bow_model true)) :
  observed_law (bow_model true) a = observed_law (bow_model false) a.
Theorem bow_positive k : positive_law (bow_model k).
Theorem bow_effects_differ (x y : assignment (bow_model true)) : y vY = false ->
  Pdo (bow_model true) [set vX] x [set vY] y < Pdo (bow_model false) [set vX] x [set vY] y.
Theorem bow_not_identifiable : ~ Identifiable R bow [set vX] [set vY].
```

### Item 10. Back-door paths, the back-door criterion and formula
**Source.**
* Pearl09, p. 114, Definition 3 (Admissible sets – the back-door criterion): "A set S is
  admissible (or “sufficient”) for adjustment if two conditions hold:
  1. No element of S is a descendant of X
  2. The elements of S “block” all “back-door” paths from X to Y, namely all paths that end
  with an arrow pointing to X.
  In this criterion, “blocking” is interpreted as in Definition 1."
* SP08, p. 1947: "A path connecting X and Y which begins with an arrow pointing to X is
  called a back-door path from X, while a path beginning with an arrow pointing away from X
  is called a front-door path from X."
* SP06, p. 3: "A d-connected path starting from a node X with an arrow pointing to X is
  called a back-door path from X."
* SP08, pp. 1948–1949: "If we can find a set Z that blocks all back-door paths from X to
  Y, we obtain the following: P(y|do(x)) = ∑_z P(y|z, do(x))P(z|do(x)). … Computing
  effects in this way is always possible if we can find a set Z blocking all back-door
  paths which contains no descendants of X. This is known as the back-door criterion …"
* Pearl09, p. 115: "In general, for multivalued variables X and Y, finding a sufficient
  set S permits us to write … P(Y = y|do(X = x)) = ∑_s P(Y = y|X = x, S = s)P(S = s)
  (25) Since all factors on the right hand side of the equation are estimable (e.g., by
  regression) from the pre-interventional data, …"
* Pearl09, p. 116: "… (because no set of observed covariates can block the paths from X
  to Y through Z_3) …"

**Rocq** (`Criteria.v`; `BackDoor.v`).
```coq
Context {n : nat}.
Implicit Types (G : graph n) (X Y S Z : {set 'I_n}).
Definition into_start (p : seq (bool * 'I_n)) : bool :=
  if p is (d, _) :: _ then ~~ d else false.
Definition out_of_start (p : seq (bool * 'I_n)) : bool :=
  if p is (d, _) :: _ then d else false.
Definition backdoor_path G (x y : 'I_n) (p : seq (bool * 'I_n)) : bool :=
  simple_path G x y p && into_start p.
Definition frontdoor_path G (x y : 'I_n) (p : seq (bool * 'I_n)) : bool :=
  simple_path G x y p && out_of_start p.
Definition backdoor_blocked G X Y S : Prop :=
  forall x y p, x \in X -> y \in Y -> backdoor_path G x y p -> blocks G S p.
Definition backdoor_criterion G X Y S : Prop :=
  [/\ S \subset observed G, S :&: de_set G X == set0 & backdoor_blocked G X Y S].
Definition bZ : 'I_3 := @Ordinal 3 0 isT.
Definition bX : 'I_3 := @Ordinal 3 1 isT.
Definition bY : 'I_3 := @Ordinal 3 2 isT.
Definition bd_edge (a b : 'I_3) : bool :=
  (nat_of_ord a, nat_of_ord b) \in [:: (0, 1); (0, 2); (1, 2)].
Definition bdG : graph 3 := Graph bd_edge set0.
```

**Readings.**
* 20: a back-door path is a simple path whose edge at x points into x (also from a latent
  parent); blocking is separate, since Def. 3 asks S to block them, so SP06's
  "d-connected" is not part of it. For sets: from a vertex of X to a vertex of Y.
* 21 (revised in R5): the criterion is a property of sets X, Y, S: S observed (Pearl09
  p. 116, p. 115: the factors are estimated from data); S ∩ De(X) = ∅ with reflexive De
  (so S ∩ X = ∅); S blocks every back-door path from X to Y. Pairwise disjointness is not
  part of it (Def. 3 does not ask it).
* 50: the back-door graph is Pearl09's Markovian eq. (24) with the single parent Z of X,
  also a parent of Y (SP08 Fig. 2 (c), (d) without their arcs). The formulas are proved
  on this graph and on the front-door graph only, not for every graph.
* 49 (a representation): x and y are read off one assignment a; the sum over the values z
  of Z uses `upd a bZ z`; P(Y = y|X = x, S = s) is `cond M [set bY] [set bX; bZ]`.
* 51: eqs. (25), (26) are stated under `positive_law M`, so that every conditioning event
  has positive probability.

**Theorems.**
```coq
Theorem bdG_backdoor : backdoor_criterion bdG [set bX] [set bY] [set bZ].
Theorem bdG_empty_not_backdoor : ~ backdoor_criterion bdG [set bX] [set bY] set0.
Variable R : numFieldType.
Variable M : pcm R bdG.
Theorem backdoor_formula (a : assignment M) : positive_law M ->
  Pdo M [set bX] a [set bY] a =
  \sum_(z : value M bZ) cond M [set bY] [set bX; bZ] (upd a bZ z)
                       * prob M [set bZ] (upd a bZ z).
```

### Item 11. The front-door criterion and formula; the front-door effect is identifiable
**Source.**
* SP08, p. 1949: "Surprisingly, it is sometimes possible to identify the effect of X on Y
  even in the presence of such a confounder. To do so, we want to find a set Z located
  downstream of X but upstream of Y, such that the downward flow of the effect of X on Y
  can be decomposed into the flow from X to Z, and the flow from Z to Y. Clearly, in order
  for this to happen Z must d-separate all front-door paths from X to Y. However, in order
  to make sure that the component effects P(z|do(x)) and P(y|do(z)) are themselves
  identifiable, and combine appropriately to form P(y|do(x)), we need two additional
  assumptions: there are no back-door paths from X to Z, and all back-door paths from Z to
  Y are blocked by X. It turns out that these three conditions imply that
  P(y|do(x)) = ∑_z P(y|do(z))P(z|do(x)), and the latter two conditions further imply that
  the first term is identifiable by the back-door criterion and equal to
  ∑_z [sic] P(y|z, x)P(x), while the second term is equal to P(z|x). Whenever these three
  conditions hold, the effect of X on Y is identifiable. This is known as the front-door
  criterion (Pearl, 1995, 2000). The front-door criterion holds in the graph shown in
  Fig. 2 (e)."
* Pearl09, p. 116: "… yet P(y|do(x)) can be estimated in two steps; first we estimate
  P(w_3|do(x)) = P(w_3|x) (by virtue of the fact that there exists no unblocked back-door
  path from X to W_3), second we estimate P(y|do(w_3)) (since X constitutes a sufficient
  set for the effect of W_3 on Y) and, finally, we combine the two effects together and
  obtain P(y|do(x)) = ∑_{w_3} P(w_3|do(x))P(y|do(w_3)) (26) …"

**Rocq** (`Criteria.v`, same section as item 10; `FrontDoor.v`).
```coq
Definition intercepts G X Y Z : Prop :=
  forall x y (p : seq 'I_n), x \in X -> y \in Y -> directed_path G x y p ->
    has (fun v => v \in Z) p.
Definition frontdoor_criterion G X Y Z : Prop :=
  [/\ Z \subset observed G, intercepts G X Y Z, backdoor_blocked G X Z set0
    & backdoor_blocked G Z Y X].
Definition frontdoor_blocked G X Y Z : Prop :=
  forall x y p, x \in X -> y \in Y -> frontdoor_path G x y p -> blocks G Z p.
Definition fU : 'I_4 := @Ordinal 4 0 isT.
Definition fX : 'I_4 := @Ordinal 4 1 isT.
Definition fZ : 'I_4 := @Ordinal 4 2 isT.
Definition fY : 'I_4 := @Ordinal 4 3 isT.
Definition fd_edge (a b : 'I_4) : bool :=
  (nat_of_ord a, nat_of_ord b) \in [:: (0, 1); (0, 3); (1, 2); (2, 3)].
Definition fdG : graph 4 := Graph fd_edge [set fU].
```

**Readings.**
* 22: "Z must d-separate all front-door paths from X to Y" admits (a) Z blocks every path
  from X to Y whose first edge leaves X, or (b) every directed path from X to Y meets Z.
  (b) is taken (weaker, so the formula proved under it covers (a); it is what "the flow
  from X to Z, and the flow from Z to Y" describes); (a) is also defined. "No back-door
  paths from X to Z", read literally, fails in the paper's own Fig. 2 (e) (X ↔ Y ← Z), so
  it is read as "none is d-connected given ∅" (SP06 p. 3; Pearl09 p. 116 "no unblocked
  back-door path"). "All back-door paths from Z to Y are blocked by X": as written.
* 23: "∑_z P(y|z, x)P(x)" is read as an apparent misprint for ∑_{x′} P(y|z, x′)P(x′)
  (the back-door formula with S = X sums over X, and P(y|do(z)) fixes z). The front-door
  formula is P(y|do(x)) = ∑_z P(z|x) ∑_{x′} P(y|z, x′)P(x′).
* 50: the front-door graph is SP08 Fig. 2 (e) with the arc X ↔ Y as a latent U.
* 52: identifiability (item 8) is derived from the formula, not assumed equivalent to
  it; the formula uses marginals and conditionals of the observed law only (Pearl09
  p. 109: "Q depends on P only, and should therefore be expressible in terms of the
  parameters of P").
* 49, 51: as in item 10.

**Theorems.**
```coq
Theorem fdG_acyclic : acyclic fdG.
Theorem fdG_latent_exogenous : latent_exogenous fdG.
Theorem fdG_frontdoor : frontdoor_criterion fdG [set fX] [set fY] [set fZ].
Theorem fdG_frontdoor_paths : frontdoor_blocked fdG [set fX] [set fY] [set fZ].
Theorem fdG_no_backdoor S : ~ backdoor_criterion fdG [set fX] [set fY] S.
Variable R : numFieldType.
Variable M : pcm R fdG.
Theorem frontdoor_formula (a : assignment M) : positive_law M ->
  Pdo M [set fX] a [set fY] a =
  \sum_(z : value M fZ) cond M [set fZ] [set fX] (upd a fZ z)
    * (\sum_(x' : value M fX) cond M [set fY] [set fZ; fX] (upd (upd a fZ z) fX x')
                              * prob M [set fX] (upd (upd a fZ z) fX x')).
Theorem frontdoor_identifiable : Identifiable R fdG [set fX] [set fY].
```

### Item 12. Mixed graphs: induced subgraphs, G \ X, G_{X̄}, latent projection
From here on (the ID algorithm) vertices are natural numbers and sets are lists, so that
everything computes; graphs are given as in the test cases: (n, edge list, latent list).

**Source.**
* SP08, p. 1947: "We denote G_X to be the subgraph of G containing all vertices in X, and
  edges between these vertices, while the set of vertices in a given graph G is given by
  ver(G). As a shorthand, we denote G_{ver(G)\ver(G′)} as G \ G′ or G \ X, if X = ver(G′),
  and G′ is a subgraph of G."
* SP08, p. 1947: "and G_{X̄,Y̲} stands for a directed graph obtained from G by removing all
  incoming arrows to X and all outgoing arrows from Y."
* RERS, Suppl. p. 2: "For any T ⊂ V, the induced subgraph G_T of G contains the vertex set
  T, and the subset of edges in E that have both endpoints in T."
* RERS, Suppl. p. 1: "A directed mixed graph G(V) is a graph with a set of vertices V, and
  a set of edges E which are each either directed (→) or bidirected (↔)."
* RERS, Suppl. p. 3, Definition A.2 (latent projection): "Let G be an ADMG with vertex set
  V ∪̇ L where the vertices in V are observed, those in L are latent and ∪̇ indicates a
  disjoint union. The latent projection G(V) is a directed mixed graph with vertex set V,
  where for every pair of distinct vertices a, b ∈ V:
  (i) G(V) contains an edge a → b if there is a directed path a →···→ b on which every
  non-endpoint vertex is in L.
  (ii) G(V) contains an edge a ↔ b if there exists a path between a and b such that the
  non-endpoints are all non-colliders in L, and such that the edge adjacent to a and the
  edge adjacent to b both have arrowheads at those vertices. For example, a ↔···→ b."

**Rocq** (`MixedGraph.v`).
```coq
Definition diff (V X : seq nat) : seq nat := [seq v <- V | v \notin X].
Variables (V : seq nat) (r : rel nat).
Definition rin : rel nat := fun a b => [&& a \in V, b \in V & r a b].
Definition reach (a b : nat) : Prop :=
  a \in V /\ exists p, [/\ path rin a p, uniq (a :: p) & last a p = b].
Record mgraph := MGraph { dir : rel nat; bi : rel nat }.
Implicit Types (G : mgraph) (V X Y S : seq nat).
Definition bar G X : mgraph :=
  MGraph (fun a b => dir G a b && (b \notin X))
         (fun a b => [&& bi G a b, a \notin X & b \notin X]).
Definition projection (es : seq (nat * nat)) (L : seq nat) : mgraph :=
  MGraph (fun a b => [&& a \notin L, b \notin L & (a, b) \in es])
         (fun a b => [&& a != b, a \notin L, b \notin L
                       & has (fun l => ((l, a) \in es) && ((l, b) \in es)) L]).
Definition observed_of (n : nat) (L : seq nat) : seq nat := [seq v <- iota 0 n | v \notin L].
```

**Readings.**
* 53: the graph of each recursive call of ID is an induced subgraph of the mixed graph of
  the query, written as the pair (G, V): G \ X is (G, V \ X), G_{An(Y)} is (G, An(Y)),
  G_{S′} is (G, S′).
* 24: G_{X̄} removes every edge into X, including those from latent parents, so the arcs
  at X go too (in M_x the vertices of X use no background). ID uses G_{X̄} only through
  An(Y)_{G_{X̄}}, where only directed edges matter, so both readings give the same check.
* 54: with parentless latent vertices, the latent projection is: a → b for each edge
  between observed vertices, a ↔ b for distinct observed vertices with a common latent
  parent. Argued, not proved in Rocq; the general projection is not formalized.

### Item 13. Ancestors in a subgraph, c-components, C(G)
**Source.**
* SP08, p. 1947, Definition 8 (confounded path): "A path where all directed arrowheads
  point at observable nodes, and never away from observable nodes is called a confounded
  path."
* SP08, p. 1947, Definition 9 (c-component): "A graph G where any pair of observable nodes
  is connected by a confounded path is called a c-component (confounded component)."
* SP08, p. 1948: "… We will denote the set of maximal c-components of a given graph G by
  C(G). …"
* SP06, p. 3, Definition 3 (C-component): "Let G be a semi-Markovian graph such that a
  subset of its bidirected arcs forms a spanning tree over all vertices in G. Then G is a
  C-component (confounded component)." and: "Any causal diagram is either a C-component,
  or can be uniquely partitioned into a set C(G) of maximal C-components."
* RERS, p. 346, Definition 3: "A set of vertices C in a CADMG G is called
  bidirected-connected if for every pair of vertices c, d ∈ C there is a bidirected path in
  G between c and d with every vertex on the path in C. A maximal bidirected-connected set
  of vertices in V(G) is referred to as a district in G." and: "Tian and Pearl (2002) refer
  to districts in ADMGs as “c-components.”"
* RERS, Suppl. p. 2: "If a ↔ b we say that a is a sibling of b (and vice versa). The
  district of a is the set of vertices that are connected to a by a bidirected path
  (including a itself)."

**Rocq** (`MixedGraph.v`; `closure` is in the section of `rin`).
```coq
Definition cl_step (T : seq nat) : seq nat := [seq a <- V | (a \in T) || has (rin a) T].
Definition closure (S : seq nat) : seq nat :=
  iter (size V) cl_step [seq a <- V | a \in S].
Definition ccomps : seq (seq nat) := undup [seq closure [:: v] | v <- V].
Definition An G V Y : seq nat := closure V (dir G) Y.
Definition sib G : rel nat := fun a b => bi G a b || bi G b a.
Definition district G V v : seq nat := closure V (sib G) [:: v].
Definition C G V : seq (seq nat) := ccomps V (sib G).
```
**Readings.**
* 25: a confounded path is a path of bidirected arcs (in the DAG: V ← U → V ← U → … → V);
  S is a c-component when every two of its vertices are joined by one inside G_S (RERS
  Def. 3); a single vertex is one; C(G) is the partition into maximal ones.
* 56: C(G) is the list of the districts, each listed as the subsequence of V of its
  vertices; "C(G) = {G}" is "G has one c-component"; "S ∈ C(G)" is list membership.
* 3: An is reflexive (item 1).

**Theorems.**
```coq
Theorem closureP S a : reflect (exists2 b, b \in S & reach a b) (a \in closure S).
Lemma AnP G V Y a :
  reflect (exists2 y, y \in Y & reach V (dir G) a y) (a \in An G V Y).
Lemma districtP G V v a : reflect (reach V (sib G) a v) (a \in district G V v).
Lemma district_eq G V u v : u \in district G V v -> district G V u = district G V v.
Lemma CP G V S : reflect (exists2 v, v \in V & S = district G V v) (S \in C G V).
```

### Item 14. The ID algorithm (SP08 Fig. 4, lines 1–7) and the check
**Source.**
* SP08, p. 1952, Figure 4, verbatim, every line:
  ```
  function ID(y, x, P, G)
  INPUT: x,y value assignments, P a probability distribution, G a causal diagram.
  OUTPUT: Expression for P_x(y) in terms of P or FAIL(F,F').

  1 if x = ∅ return ∑_{v\y} P(v).
  2 if V \ An(Y)_G ≠ ∅
      return ID(y, x ∩ An(Y)_G, ∑_{v\An(Y)_G} P, G_{An(Y)}).
  3 let W = (V \ X) \ An(Y)_{G_{X̄}}.
      if W ≠ ∅, return ID(y, x ∪ w, P, G).
  4 if C(G \ X) = {S_1, ..., S_k}
      return ∑_{v\(y∪x)} ∏_i ID(s_i, v \ s_i, P, G).
    if C(G \ X) = {S}
  5   if C(G) = {G}, throw FAIL(G, G ∩ S).
  6   if S ∈ C(G) return ∑_{s\y} ∏_{{i|V_i∈S}} P(v_i | v_π^{(i−1)}).
  7   if (∃S′) S ⊂ S′ ∈ C(G) return ID(y, x ∩ S′,
        ∏_{{i|V_i∈S′}} P(V_i | V_π^{(i−1)} ∩ S′, v_π^{(i−1)} \ S′), G_{S′}).
  ```
  Caption: "Figure 4: A complete identification algorithm. FAIL propagates through
  recursive calls like an exception, and returns the hedge which witnesses
  non-identifiability. V_π^{(i−1)} is the set of nodes preceding V_i in some topological
  ordering π in G."
* SP06, p. 4, Figure 2 (the same algorithm), the lines that differ in print: "INPUT: x,y
  value assignments, P a probability distribution, G a causal diagram (an I-map of P)."
  "2 if V ≠ An(Y)_G, return ID(y, x ∩ An(Y)_G, P(An(Y)), An(Y)_G)." "5 if C(G) = {G},
  throw FAIL(G, S)." "Figure 2: [...] π is some topological ordering of nodes in G."
* SP08, p. 1952: "… Line 5 fails because it finds two C-components, the graph G itself,
  and a subgraph S that does not contain any X nodes. [...] …"
* SP08, p. 1953: "Theorem 18 ID is complete."
* SP08, p. 1970, Theorem 38 (soundness): "Whenever ID returns an expression for P_x(y), it
  is correct."

**Rocq** (`IdAlgorithm.v`).
```coq
Inductive outcome := Returns | Fails | Calls of seq (seq nat * seq nat * seq nat).
Definition S_of (G : mgraph) (V X : seq nat) : seq nat := head [::] (C G (diff V X)).
Definition above (CG : seq (seq nat)) (S : seq nat) : seq nat :=
  head [::] [seq T <- CG | all (fun v => v \in T) S].
Definition S'_of (G : mgraph) (V X : seq nat) : seq nat := above (C G V) (S_of G V X).
Definition W_of (G : mgraph) (V X Y : seq nat) : seq nat :=
  [seq v <- V | (v \notin X) && (v \notin An (bar G X) V Y)].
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
Definition all_some (rs : seq (option bool)) : option bool :=
  if all (fun r => r != None) rs then Some (all (fun r => r == Some true) rs) else None.
Fixpoint ID (k : nat) (G : mgraph) (V X Y : seq nat) : option bool :=
  if k is k'.+1 then
    match (id_step G V X Y).2 with
    | Returns => Some true
    | Fails => Some false
    | Calls cs => all_some [seq ID k' G c.1.1 c.1.2 c.2 | c <- cs]
    end
  else None.
Definition mu (V X : seq nat) : nat := size V * size V + count (fun v => v \notin X) V.
Definition fuel (V : seq nat) : nat := (size V * size V + size V).+1.
Definition id_check (G : mgraph) (V X Y : seq nat) : bool := ID (fuel V) G V X Y == Some true.
Definition id_case_check (g : nat * seq (nat * nat) * seq nat) (X Y : seq nat) : bool :=
  let: (n, es, L) := g in id_check (projection es L) (observed_of n L) X Y.
```
**Readings.**
* 28: the check is the control flow of lines 1–7 on (G, X, Y): true when every call ends
  at line 1 or 6, false at line 5 (FAIL); P never affects a test and is dropped.
* 31: "x = ∅" is read as "X is empty". Inputs: X, Y disjoint sets of observed vertices,
  Y nonempty (not tested by the check; the test cases guarantee them).
* 26: line 4 applies only when C(G \ X) has k ≥ 2 elements; with k = 1 it would call ID
  on the same input forever. Lines 5–7 handle k = 1.
* 30: "⊂" is proper inclusion; S′ is the unique c-component of G containing S; lines 5–7
  are exhaustive.
* 29: only the failure is formalized (FAIL ↦ false); the hedge is not returned (SP08 and
  SP06 print its second component differently).
* 58: line 4 returns iff every call returns; evaluating all calls gives the same Boolean
  as stopping at the first FAIL.
* 32: π is any topological order; it occurs only in returned expressions, never in a test.
* 55: Fig. 4 does not state termination; the recursion is by fuel, and the fuel
  |V|² + |V| + 1 is proved sufficient (the measure |V|² + |V \ X| decreases at every call).

**Theorems** (`IdAlgorithm.v`; `IdExamples.v`, each graph in the format (n, edges,
latent), one latent vertex per bidirected arc of the figure; e.g. Fig. 1 (a), X=0, Y=1,
X → Y, X ↔ Y, is `(3, [:: (0, 1); (2, 0); (2, 1)], [:: 2])`).
```coq
Theorem ID_total k G V X Y : mu V X < k -> defined (ID k G V X Y).
Theorem ID_terminates G V X Y : defined (ID (fuel V) G V X Y).
Theorem id_check_false G V X Y : ~~ id_check G V X Y -> ID (fuel V) G V X Y = Some false.
Theorem bow_id : id_case_check fig1a [:: 0] [:: 1] = false.
Theorem fig1_id :
  [&& ~~ id_case_check fig1a [:: 0] [:: 1], ~~ id_case_check fig1b [:: 0] [:: 2],
      ~~ id_case_check fig1c [:: 0] [:: 2], ~~ id_case_check fig1d [:: 0] [:: 2],
      ~~ id_case_check fig1e [:: 1] [:: 2], ~~ id_case_check fig1f [:: 0] [:: 2],
      ~~ id_case_check fig1g [:: 0] [:: 3] & ~~ id_case_check fig1h [:: 1] [:: 3]].
Theorem frontdoor_id : id_case_check fig2e [:: 0] [:: 2] = true.
Theorem fig2_id :
  [&& id_case_check fig2a [:: 0] [:: 1], id_case_check fig2b [:: 0] [:: 2],
      id_case_check fig2c [:: 1] [:: 2], id_case_check fig2d [:: 1] [:: 2],
      id_case_check fig2e [:: 0] [:: 2], id_case_check fig2f [:: 0] [:: 3]
    & id_case_check fig2g [:: 1] [:: 4]].
Theorem backdoor_id : id_case_check bd_graph [:: 1] [:: 2] = true.
Definition fig3a : cgraph :=
  (9, [:: (0, 1); (1, 2); (3, 4); (5, 0); (5, 2); (6, 0); (6, 3); (7, 1); (7, 3);
         (8, 0); (8, 4)], [:: 5; 6; 7; 8]).
Theorem fig3a_id : id_case_check fig3a [:: 1] [:: 2; 4] = true.
Theorem fig3b_id : id_case_check fig3b [:: 1] [:: 2; 4] = false.
Theorem fig6_id :
  ~~ id_case_check fig6a [:: 0] [:: 2] && id_case_check fig6b [:: 0] [:: 2].
Theorem fig3a_lines :
  ID_lines (fuel V3a) G3a V3a [:: 1] [:: 2; 4] = [:: 3; 4; 2; 7; 2; 1; 2; 1; 2; 6].
```

Expected answers, from the papers: Fig. 1, all not identifiable (caption, p. 1946);
Fig. 2, all identifiable (caption, p. 1948); Fig. 3 (a) identifiable, (b) not (pp. 1950,
1951); Fig. 6 (a) not, (b) identifiable (p. 1953).

**Readings on the figures.**
* 33: "C(G \ {X}) = {G}" in the run on Fig. 3 (a) (pp. 1952–1953) is read as an apparent
  misprint for C(G \ {X}) = {G \ {X}}.
* 34: the run's final formula "∑_{w_2} P(y_1, w_2) ∑_{w_1} …" is read as an apparent
  misprint for ∑_{w_2} P(w_2, y_2) ∑_{w_1} P(y_1|x, w_1)P(w_1), since two sentences earlier
  the factor is derived as P(w_2, y_2).
* 57: Fig. 3 (a) as drawn has no arc W_2 ↔ Y_2 (checked against the drawing), so
  C(G \ {X, W_1}) has three c-components where the text says "{Y_1, W_2 → Y_2}"; the
  computed run makes two calls where the text makes one; the answer is the same.

### Item 15. The semantics of a formula and of P_x(w) on the test cases, and the link
The test cases (an exported corpus) come with formulas such as the back-door and
front-door formulas, and finite models with rational parameters. The specification of
these cases (not a paper) says:

* "A model of a graph `g` (SP08 Def. 1, with finite value sets and rational parameters)
  is a triple `(card, laws, tables)` … The law of a latent vertex `l` is a list of
  `card(l)` rationals … The rationals sum to exactly 1. … The table of an observed vertex
  `v` with parents `p_1 < ... < p_k` in `g` (latent and observed parents alike) is a list
  of length `card(p_1) · ... · card(p_k)` … The function of `v` maps parent values
  `a_1, ..., a_k` to the entry at their mixed-radix index … All randomness comes from the
  latent vertices; a private error term of an observed vertex is a latent vertex with that
  single child."
* "A background assignment `u` gives a value to every latent vertex; its probability is
  `P(u) = ∏_l law_l(u_l)`. … For a set `X` of observed vertices with values `x`, the solution
  of the submodel `M_x` at `u` gives every latent vertex its value in `u`, every vertex of
  `X` its value in `x`, and every other observed vertex the value of its function at the
  values of its parents … `P_x(w) = ∑_{u : the solution of M_x at u agrees with w on W}
  P(u)` (SP08 p. 1944)."
* "`fP Ys Zs Xs` ↦ `P_{σ(Xs)}(σ(Ys), σ(Zs)) / P_{σ(Xs)}(σ(Zs))` … `fSum Vs a` ↦ the sum,
  over all assignments `s` of values to `Vs`, of the value of `a` at the environment σ
  updated by `s` … Division by zero gives 0 … A vertex is **free** in a formula when it occurs
  in an `fP` term and no enclosing `fSum` binds it."
* "Let `W` be the set of free vertices of `f` that are not in `X ∪ Y`. `expected` is
  `true` exactly when, for every model in `models`, all values `x` of `X`, `y` of `Y` and
  `w` of `W`, the value of `f` at the environment `(x, y, w)` equals `P_x(y)` in that
  model."

The paper sources are those of items 5 and 6 (SP08 p. 1944, p. 1953; Pearl09 eq. (7)).

**Rocq** (`CorpusFormat.v`, `FormulaSem.v`: the semantics, computed over a record `o` of
field operations, `fsum`/`fprod` its sums and products, `lawval o q` a rational in it;
`c : cmodel` is the model prepared for computation by `cm_of`, not shown: the theorem
`px_def_Pdo` below ties the result to the model `cpcm` built from the raw data).
```coq
Inductive formula : Type :=
| fOne : formula
| fP : seq nat -> seq nat -> seq nat -> formula
| fMul : formula -> formula -> formula
| fDiv : formula -> formula -> formula
| fSum : seq nat -> formula -> formula.
Fixpoint assigns (cs : seq nat) : seq (seq nat) :=
  if cs is c :: cs' then [seq i :: s | i <- iota 0 c, s <- assigns cs'] else [:: [::]].
Fixpoint mr (cs vs : seq nat) : nat :=
  match cs, vs with
  | c :: cs', v :: vs' => v * foldr muln 1 cs' + mr cs' vs'
  | _, _ => 0
  end.
Definition upd_env (s Vs vals : seq nat) : seq nat :=
  foldl (fun s p => set_nth 0 s p.1 p.2) s (zip Vs vals).
Definition restr (s Vs : seq nat) : seq nat := [seq nth 0 s v | v <- Vs].
Definition agreel (W a b : seq nat) : bool := all (fun v => nth 0 a v == nth 0 b v) W.
Definition cv (card : seq nat) (v : nat) : nat := (nth 1 card v).-1.
Definition cards (card : seq nat) (Vs : seq nat) : seq nat := [seq (cv card v).+1 | v <- Vs].
Definition clamp (card : seq nat) (v k : nat) : nat := if k < (cv card v).+1 then k else 0.
Definition parents (n : nat) (es : seq (nat * nat)) (v : nat) : seq nat :=
  [seq p <- iota 0 n | (p, v) \in es].
Definition observed_vs (n : nat) (L : seq nat) : seq nat := [seq v <- iota 0 n | v \notin L].
Definition law_den (law : seq rational) : N := foldr (fun q d => N.lcm (N.of_nat q.2) d) N1 law.
Definition law_wt (D : N) (q : rational) : N := N.mul (N.of_nat q.1) (N.div D (N.of_nat q.2)).
Definition law_wts (law : seq rational) : seq N := [seq law_wt (law_den law) q | q <- law].
Definition law_ok (k : nat) (law : seq rational) : bool :=
  [&& size law == k, all (fun q => 0 < q.2) law & N.eqb (sumN (law_wts law)) (law_den law)].
Record cmodel := CModel {
  c_n : nat; c_L : seq nat; c_card : seq nat;
  c_pl : seq (seq nat); c_tabs : seq (seq nat); c_lawr : seq (seq rational);
  c_D : N; c_ord : seq nat; c_topo : bool; c_bgw : seq (seq nat * N)
}.
Variable c : cmodel.
Definition pars (v : nat) : seq nat := nth [::] (c_pl c) v.
Definition tabv (v : nat) : seq nat := nth [::] (c_tabs c) v.
Definition ccards (Vs : seq nat) : seq nat := cards (c_card c) Vs.
Definition bgcards : seq nat :=
  [seq (if v \in c_L c then cv (c_card c) v else 0).+1 | v <- iota 0 (c_n c)].
Definition cval (Xs x s : seq nat) (a : seq nat) (v : nat) : nat :=
  clamp (c_card c) v
    (if v \in Xs then nth 0 x v
     else if v \in c_L c then nth 0 s v
     else nth 0 (tabv v) (mr (ccards (pars v)) (restr a (pars v)))).
Definition one_pass (Fv : seq nat -> nat -> nat) (ord a : seq nat) : seq nat :=
  foldl (fun a v => set_nth 0 a v (Fv a v)) a ord.
Definition jstep (Fv : seq nat -> nat -> nat) (a : seq nat) : seq nat :=
  [seq Fv a v | v <- iota 0 (c_n c)].
Definition csol (Xs x s : seq nat) : seq nat :=
  if c_topo c then one_pass (cval Xs x s) (c_ord c) s
  else iter (c_n c) (jstep (cval Xs x s)) s.
Definition PuF {F} (o : fops F) (s : seq nat) : F :=
  fprod o [seq lawval o (nth (0, 1) (nth [::] (c_lawr c) l) (nth 0 s l)) | l <- c_L c].
Definition px_def {F} (o : fops F) (Xs x W w : seq nat) : F :=
  fsum o [seq PuF o s | s <- assigns bgcards & agreel W (csol Xs x s) w].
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
Fixpoint free_vs (f : formula) : seq nat :=
  match f with
  | fOne => [::]
  | fP Ys Zs Xs => Ys ++ Zs ++ Xs
  | fMul f1 f2 | fDiv f1 f2 => free_vs f1 ++ free_vs f2
  | fSum Vs f1 => [seq v <- free_vs f1 | v \notin Vs]
  end.
Notation result F := (seq nat * F * F * bool * bool)%type.
```

The model as a model of item 3 (`FormulaLink.v`; `cgraph n es L` is the graph of item 1
with the edges of `es` and the latent set `L`):
```coq
Variables (R : numFieldType) (n : nat) (es : seq (nat * nat)) (L : seq nat).
Variables (card : seq nat) (laws : seq (seq rational)) (tables : seq (seq nat)).
Local Notation G := (cgraph n es L).
Local Notation cm := (cm_of (n, es, L) (card, laws, tables)).
Definition lawv (l : nat) : seq rational := nth [::] laws (index l L).
Definition lawR (l e : nat) : R :=
  if law_ok (cv card l).+1 (lawv l) then ratR (nth (0, 1)%nat (lawv l) e)
  else (((e == 0)%nat)%:R)%R.
Definition blaw (v e : nat) : R := if v \in L then lawR v e else 1%R.
Definition bgc (v : nat) : nat := if v \in L then cv card v else 0.
Definition parsO (v : 'I_n) : seq 'I_n :=
  [seq p <- enum 'I_n | (nat_of_ord p, nat_of_ord v) \in es].
Definition pmech (v : 'I_n) (a : {dffun forall w : 'I_n, 'I_(cv card w).+1})
    (e : 'I_(bgc v).+1) : 'I_(cv card v).+1 :=
  inord (if nat_of_ord v \in L then nat_of_ord e
         else nth 0 (nth [::] tables (index (nat_of_ord v) (observed_vs n L)))
                (mr (cards card (parents n es v)) [seq nat_of_ord (a p) | p <- parsO v])).
Definition cpcm : pcm R G :=
  PCM (fun v : 'I_n => ('I_(cv card v).+1 : finType)) value_inh
    (fun v : 'I_n => ('I_(bgc v).+1 : finType)) (fun v e => blaw v e) blaw_ge0 blaw_sum1
    pmech pmech_local.
Definition afin (a : seq nat) : {dffun forall v : 'I_n, 'I_(cv card v).+1} :=
  finfun (fun v : 'I_n => inord (nth 0 a v)).
Definition ratR {R : numFieldType} (q : rational) : R := (q.1)%:R / (q.2)%:R.
```

**Readings.**
* 67: the semantics is written once over field operations: the test run uses exact
  rationals, the proofs any MathComp number field R; that the rational instance computes
  what R = ℚ computes is not proved, it is the same code.
* 68: a table entry out of range is read as 0 (`clamp`), as `inord` does in `cpcm`.
* 69: a law is well-formed when it has card(l) entries, positive denominators, and its
  rationals sum to exactly 1 (checked over the least common denominator).
* 70: in `cpcm` only, a malformed law is replaced by the point mass at 0, so that `cpcm`
  is a model in every case; the theorems assume every law well-formed.
* 71: the solution is computed along a topological order found by Kahn's rounds and
  checked; otherwise by n rounds of the equations. Either way it is item 3's `sol`.
* 72: the environment (x, y, w) gives X, Y, W those values and 0 to every other vertex
  (never read); free vertices are those of fP terms not bound by an enclosing fSum.
* 75: "positive" is P(v) > 0 for every assignment v of all observed vertices.

**Theorems** (`FormulaLink.v`; then `FormulaFast.v`, in a section with the same
variables and those below). `model_eval` evaluates a case in a model: its second
component lists one `result` per environment (x, y, w), with the values, the formula's
value, P_x(y), the zero-denominator flag and their equality; it computes through tables
proved equal to `feval`.
```coq
Theorem px_def_Pdo Xs x W w :
  acyclic G -> uniq L -> all (fun l => (l < n)%nat) L ->
  all (fun l => law_ok (cv card l).+1 (lawv l)) L ->
  all (fun v => (v < n)%nat) W -> {in W, forall v, (nth 0 w v < (cv card v).+1)%nat} ->
  px_def cm (Rops R) Xs x W w
  = Pdo cpcm [set v : 'I_n | nat_of_ord v \in Xs] (afin x)
        [set v : 'I_n | nat_of_ord v \in W] (afin w).
Variable c : cmodel.
Hypothesis Hc : c = cm_of (n, es, L) (card, laws, tables).
Hypothesis Ln : all (fun l => (l < n)%nat) L.
Hypothesis LO : all (fun l => law_ok (cv card l).+1 (nth [::] laws (index l L))) L.
Theorem model_eval_spec X Y f res :
  acyclic (cgraph n es L) -> uniq L -> obs_set n L Y -> formula_wf n L f ->
  res \in (model_eval (Rops R) (n, es, L) X Y f (card, laws, tables)).2 ->
  exists s, [/\ inr card s, res.1.1.1.2 = (feval c (Rops R) s f).1,
                res.1.2 = (feval c (Rops R) s f).2 &
                res.1.1.2 = Pdo (cpcm R n es L card laws tables)
                              [set v : 'I_n | nat_of_ord v \in X] (afin n card s)
                              [set v : 'I_n | nat_of_ord v \in Y] (afin n card s)].
```

## 4. Readings that read a printed sentence against its letter

These are readings taken for this formalization, not claims of errors in the literature;
none has been checked against published errata.

* **1** (Pearl09 eq. (10), p. 109): "P(M_1) = P(M_1)" read as P(M_1) = P(M_2) (item 8).
* **22** (SP08 p. 1949): "there are no back-door paths from X to Z" does not hold, read
  literally, in the paper's own example Fig. 2 (e); read as "none is d-connected given
  the empty set" (item 11).
* **23** (SP08 p. 1949): "∑_z P(y|z, x)P(x)" read as ∑_{x′} P(y|z, x′)P(x′) (item 11).
* **33** (SP08 pp. 1952–1953): "C(G \ {X}) = {G}" read as C(G \ {X}) = {G \ {X}} (item 14).
* **34** (SP08 p. 1953): "P(y_1, w_2)" in the final formula read as P(w_2, y_2) (item 14).
* **57** (SP08 pp. 1952–1953): "C(G \ {X, W}) = {Y_1, W_2 → Y_2}" does not fit Fig. 3 (a)
  as drawn, which gives three c-components; the answer is unchanged (item 14).
* **3** (SP08 p. 1947): the root set "{X ∈ G | De(X)_G = ∅}" would be empty under the
  reflexive descendants SP08 needs elsewhere; read as the vertices without children
  (item 1).
* **26** (SP08 Fig. 4, line 4): read literally, line 4 also matches k = 1 and then never
  terminates; read as k ≥ 2 (item 14).
* **35** (SP08 Def. 16, p. 1950, hedges, not formalized here): "R ∈ An(Y)_{G_{X̄}}", R a
  set, read as R ⊆ An(Y)_{G_{X̄}}, as in SP06 Def. 5, p. 4.

## Appendix: the V4 review and the responses

*Added after the review (unit V4 of phase V). The sections above are the material as the
reviewers saw it, made from `rocq/` at v4.395; they are not changed.*

**The reviewers.** The owner gave this material to three AI assistants: Gemini (Google);
Copilot, which is built on OpenAI models; and GPT (OpenAI). Copilot and GPT are therefore
one model family, so the review drew on two families, not three. The file was split into
parts for the reviewers, and item 9 (the bow graph) was cut off in the split: no reviewer
saw it.

**What each found**, in this project's words (the owner's summary of the answers):

* **Gemini.**
  - The most serious finding: `Identifiable` fixes the latent structure. In Lean and in
    Rocq it compares two models on the same latent DAG, while SP08 Def. 2 compares all
    models that induce the same causal diagram.
  - Pairwise disjointness of the three sets is missing from d-separation of sets and
    from the back-door and front-door criteria.
  - The assumption that latent vertices have no parents is used by the projection and by
    `id_case_check`, but not checked there.
  - The formulas are proved only on the example graphs, and ID only as a decision
    procedure (the scope stated in the preamble).
  - Positivity is handled differently from SP06 (a known choice, documented in reading
    18).
  - It also noted that the front-door criterion as defined matches Pearl09.
* **Copilot.**
  - Doubt on the front-door criterion when it is read against SP08's wording.
  - The projection is specialized to latents without parents.
  - That line 5's `size (C G V) <= 1` stands for SP08's C(G) = {G} should be documented.
  - Agreement with readings 3 and 26, calling reading 26 the most important repair.
* **GPT.** No item-by-item review; the advice that each reading should be justified by
  its alternatives and by an example where the choice matters.

**The responses**, one unit and tag each:

| finding | response | tag |
|---|---|---|
| `Identifiable` per latent DAG (Gemini) | Lean: the ID check and the identified effect depend only on the latent projection, for two latent DAGs on one vertex type (`ADMG.effect_eq_of_proj`); `docs/definitions.md` section 8 says that `Identifiable` is per latent DAG and cites the theorem. The Rocq `Identifiable` is per graph as well; the theorem is in Lean only | v4.396 |
| disjointness (Gemini) | Rocq: d-separation of sets, d-connection, and the back-door and front-door criteria ask their three sets to be pairwise disjoint (for the two criteria the owner's decision, since no page states it); readings 8, 21, 22 revised, reading 78 added; the corpus agrees on all 5 499 cases | v4.397 |
| parentless latents unchecked (Gemini; Copilot: the projection is specialized) | Rocq: `id_case_check` returns `None` when an edge ends in a latent vertex, and the corpus checker uses the same test (reading 79); the `idcheck` tool rejects such input, and every certificate proves `latents_roots` first | v4.398 |
| front-door against SP08's wording (Copilot; Gemini: matches Pearl09) | reading 22 ties each conjunct to Pearl09 p. 116, the derivation of eq. (26), as Pearl09 has no named front-door definition; it compares SP08's three conditions with the definition, and `FrontDoorReadings.v` shows where they differ (SP08's own Fig. 2 (e); a graph with two treatments). No definition changed | v4.399 |
| line 5's size (Copilot) | reading 56 and `IdLine5.v`: on a nonempty V the test `size (C G V) <= 1` is C(G) = {G}; the recursion keeps V nonempty on valid input (argued); `<= 1` makes the measure decrease on every input | v4.400 |
| alternatives and examples for readings (GPT) | readings 1, 22, 23, 26, 33, 34, 57 give their alternatives and an example where the choice matters, partly proved in `IdReadings.v`; no reading taken changed | v4.401 |
| readings 3 and 26 (Copilot agrees) | no change | — |
| scope; positivity (Gemini) | no change: the scope is stated in the preamble, positivity in reading 18 | — |

The first response covers two latent DAGs on one vertex type. The step to latent DAGs
with separate latent types, which the owner asked for after reviewing it, is proved in
unit 1b (v4.403, `ADMG.effect_eq_of_proj_sum`, for latent DAGs on `O ⊕ L₁` and `O ⊕ L₂`).
