# The source pack (unit R1)

The exact text of the published sources for every concept that units R2–R6 state. The
papers are not committed (copyright); they are downloaded with `curl -sSfL` into
`/home/johan/rocq-sources/` (one directory per paper):

* **Pearl09**: J. Pearl, "Causal inference in statistics: An overview", Statistics Surveys 3
  (2009) 96–146, https://ftp.cs.ucla.edu/pub/stat_ser/r350.pdf. Pages: the journal's
  (printed in the PDF; PDF page *k* is journal page 95 + *k*).
* **SP08**: I. Shpitser, J. Pearl, "Complete identification methods for the causal
  hierarchy", JMLR 9 (2008) 1941–1979,
  https://jmlr.org/papers/volume9/shpitser08a/shpitser08a.pdf. Pages: the journal's (PDF
  page *k* is journal page 1940 + *k*).
* **SP06**: I. Shpitser, J. Pearl, "Identification of conditional interventional
  distributions", UAI 2006, https://arxiv.org/pdf/1206.6876. Pages: the PDF's (1–8; the
  PDF has no journal page numbers).
* **RERS**: T. S. Richardson, R. J. Evans, J. M. Robins, I. Shpitser, "Nested Markov
  properties for acyclic directed mixed graphs", Annals of Statistics 51 (2023),
  https://arxiv.org/pdf/1701.06686v6, with its supplement (PDF pages 39–91 of the same
  file). Pages: the numbers printed in the arXiv v6 PDF (main text 334–371, PDF page *k* is
  printed page 333 + *k*; the journal's range is 334–361, so the arXiv layout is not the
  journal's), and "Suppl. p. *k*" for the supplement's own numbers (PDF page 38 + *k*).

Transcription of formulas: subscripts are written `_{...}`, superscripts `^{...}`, an
overline (incoming arrows removed) as `X̄`, an underline (outgoing arrows removed) as `Z̲`.
Bold (sets, and value assignments to sets) is not marked. Quotes are verbatim, with `[sic]`
where the printed text has an evident misprint (the reading taken is in `DEFINITIONS.md`).

---

## R2. Graphs and d-separation

### R2.1 Directed graph, directed acyclic graph

Used in: R2.

* RERS, Suppl. p. 1 (Section A.1): "A directed graph G(V) is similar but the edge set
  consists of ordered pairs: E ⊆ {(a, b) ∈ V × V : a ≠ b}; if (a, b) ∈ E we write a → b. A
  directed acyclic graph (DAG) is subject to the restriction that there are no directed
  cycles v → ··· → v."
* RERS, Suppl. p. 2 (Section A.1): "A directed cycle is a path of the form v → ··· → w
  along with an edge w → v."
* Pearl09, p. 110: "Causal analysis in graphical models begins with the realization that
  all causal effects are identifiable whenever the model is Markovian, that is, the graph
  is acyclic (i.e., containing no directed cycles) and all the error terms are jointly
  independent."
* SP08, p. 1944: "The second is that all induced graphs must be acyclic."

### R2.2 Parents and children

Used in: R2.

* Pearl09, p. 105: "For example, an arrow X → Y designates X as a parent of Y and Y as a
  child of X."
* RERS, Suppl. p. 1 (Section A.1): "Let a, b and d be vertices in a directed mixed graph G.
  If b → a then we say that b is a parent of a, and a is a child of b."
* SP08, p. 1947: "We denote Pa(.)_G, Ch(.)_G, An(.)_G, De(.)_G as the sets of parents,
  children, ancestors, and descendants of a given set in G."

### R2.3 Ancestors and descendants

Used in: R2 (and R6: ancestors in a subgraph).

* Pearl09, pp. 104–105: "In reading path diagrams, it is common to use kinship relations
  such as parent, child, ancestor, and descendent, the interpretation of which is usually
  self evident."
* RERS, Suppl. pp. 1–2 (Section A.1): "A vertex a is said to be an ancestor of a vertex d
  if either there is a directed path a →···→ d from a to d, or a = d; similarly d is said to
  be a descendant of a. If this is not the case we say that d is a non-descendant of a."
* RERS, Suppl. p. 2 (Section A.1): "We apply these definitions disjunctively to sets, e.g.
  an_G(A) = ⋃_{a∈A} an_G(a). A set of vertices A in G is called ancestral if
  an_G(a) ⊆ A whenever a ∈ A."
* RERS, p. 344 (Section 2.1): "By convention, every vertex is its own ancestor and
  descendant, so an_G(a) ∩ de_G(a) = {a}."
* SP08, p. 1947: "We will call the set {X ∈ G | De(X)_G = ∅} the root set of G."
* SP06, p. 2: "We will use some graph-theoretic abbreviations: Pa(Y)_G, An(Y)_G, and
  De(Y)_G will denote the set of (observable) parents, ancestors, and descendants of the
  node set Y in G, respectively. We will omit the graph subscript if the graph in question
  is assumed or obvious."

### R2.4 Paths and directed paths

Used in: R2.

* Pearl09, p. 105: "A “path” is any consecutive sequence of edges, solid or dashed."
* SP08, p. 1945: "By a path we mean a sequence of distinct nodes where each node is
  connected to the next in the sequence by an edge."
* RERS, Suppl. p. 1 (Section A.1): "A path in any of our graphs G is a sequence of
  distinct, adjacent edges, of any type or orientation, between distinct vertices. The
  first and last vertices on the path are the endpoints. In mixed graphs it is necessary to
  specify a path as a sequence of edges rather than vertices because it is possible that
  there is both a directed and a bidirected edge between the same pair of vertices. A path
  of the form a →···→ b is a directed path from a to b; similarly, paths of the form
  a −···− b or a ↔···↔ b are respectively undirected or bidirected paths between a and b."

### R2.5 Colliders (collision nodes) and non-colliders

Used in: R2.

* Pearl09, p. 106: "Likewise, the path U_Z → Z → X ← U_X is blocked by the null set {∅}
  but is not blocked by S = {Y}, since Y is a descendant of the collider X. [...] This
  special handling of colliders (e.g., Z → X ← U_X)) reflects a general phenomenon known as
  Berkson's paradox".
* RERS, Suppl. p. 2 (Section A.2): "A non-endpoint vertex z on a path is a collider on the
  path if the edges preceding and succeeding z on the path both have an arrowhead at z,
  i.e. → z ←, ↔ z ↔, ↔ z ←, → z ↔. A non-endpoint vertex z on a path which is not a
  collider is a non-collider on the path, i.e. ← z →, ← z ←, → z →, ↔ z →, ← z ↔."

### R2.6 Blocking and d-separation (Pearl09 Def. 1)

Used in: R2.

* Pearl09, p. 106, Definition 1 (d-separation): "A set S of nodes is said to block a path
  p if either (i) p contains at least one arrow-emitting node that is in S, or (ii) p
  contains at least one collision node that is outside S and has no descendant in S. If S
  blocks *all* paths from X to Y, it is said to “d-separate X and Y,” and then, X and Y are
  independent given S, written X⊥⊥Y|S."
* Pearl09, p. 106 (the example that follows): "To illustrate, the path U_Z → Z → X → Y is
  blocked by S = {Z} and by S = {X}, since each emits an arrow along that path."

### R2.7 d-separation of sets (the set form)

Used in: R2.

* SP08, p. 1945, Definition 4 (d-separation): "A path p in G is said to be d-separated by
  a set Z if and only if either
  1 p contains one of the following three patterns of edges: I → M → J, I ↔ M → J, or
  I ← M → J, such that M ∈ Z, or
  2 p contains one of the following three patterns of edges: I → M ← J, I ↔ M ← J,
  I ↔ M ↔ J, such that De(M)_G ∩ Z = ∅.
  Two sets X, Y are said to be d-separated given Z in G if all paths from X to Y in G are
  d-separated by Z. Paths or sets which are not d-separated are said to be d-connected."
* SP06, p. 3, Definition 1 (d-separation): "A path p in G is said to be d-separated by a
  set Z if and only if either 1 p contains a chain I → M → J or fork I ← M → J, such that
  M ∈ Z, or 2 p contains an inverted fork I → M ← J such that De(M)_G ∩ Z = ∅. Two sets X,
  Y are said to be d-separated given Z in G if all paths from X to Y in G are d-separated
  by Z."
* RERS, Suppl. pp. 2–3 (Section A.2): "A path between vertices a and b in a mixed graph G
  is said to be m-connecting given a set C in G if every non-collider on the path is not in
  C, and every collider on the path is an ancestor of C in G. If there is no path
  m-connecting a and b given C, then a and b are said to be m-separated given C. Sets A and
  B are said to be m-separated given C, if for all a, b, with a ∈ A and b ∈ B, a and b are
  m-separated given C. Note that if G is a DAG then the above definition is identical to
  Pearl's d-separation criterion; see (Pearl, 1988)."
* SP08, p. 1946: "We will abbreviate this statement of d-separation, and corresponding
  independence by (X ⊥⊥ Y|Z)_G, following the notation of Dawid (1979)."

---

## R3. Causal models, interventions, factorization

### R3.1 Probabilistic causal model (SP08 Def. 1)

Used in: R3.

* SP08, p. 1943, Definition 1: "A probabilistic causal model (PCM) is a tuple
  M = ⟨U, V, F, P(u)⟩, where
  • U is a set of background or exogenous variables, which cannot be observed or
  experimented on, but which affect the rest of the model.
  • V is a set {V_1, ..., V_n} of observable or endogenous variables. These variables are
  functionally dependent on some subset of U ∪ V.
  • F is a set of functions {f_1, ..., f_n} such that each f_i is a mapping from a subset
  of U ∪ V \ {V_i} to V_i, and such that ⋃F is a function from U to V.
  • P(u) is a joint probability distribution over U."
* SP08, p. 1944: "The set of functions F in this definition corresponds to the causal
  mechanisms, while U represents the background context that influences the observable
  domain of discourse V, yet remains outside it. Our ignorance of the background context is
  represented by a distribution P(u). This distribution, together with the mechanisms in F,
  induces a distribution P(v) over the observable domain."
* Pearl09, p. 107 (eq. (5)): "z = f_Z(u_Z), x = f_X(z, u_X), y = f_Y(x, u_Y) (5) where
  U_Z, U_X and U_Y are assumed to be jointly independent but, otherwise, arbitrarily
  distributed. Each of these functions represents a causal process (or mechanism) that
  determines the value of the left variable (output) from those on the right variables
  (inputs). The absence of a variable from the right hand side of an equation encodes the
  assumption that Nature ignores that variable in the process of determining the value of
  the output variable."
* SP06, p. 2: "A probabilistic causal model is a tuple M = ⟨U, V, F, P(U)⟩, where V is a
  set of observable variables, U is a set of unobservable variables distributed according
  to P(U), and F is a set of functions. Each variable V ∈ V has a corresponding function
  f_V ∈ F that determines the value of V in terms of other variables in V and U. The
  distribution on V induced by P(U) and F will be denoted P(V)."

### R3.2 The causal diagram of a model

Used in: R3.

* SP08, p. 1944: "The causal diagram, our vehicle for expressing causal assumptions, is
  defined by the causal model as follows. Each observable variable V_i ∈ V corresponds to a
  vertex in the graph. Any two variables V_i ∈ U ∪ V, V_j ∈ V such that V_i appears in the
  description of f_j are connected by a directed arrow from V_i to V_j. [...] A graph
  defined as above from a causal model M is said to be a causal diagram induced by M.
  Graphs induced by semi-Markovian models are themselves called semi-Markovian."
* SP08, p. 1946: "Note that it's easy to rephrase the above theorem in terms of ordinary
  directed acyclic graphs, since each semi-Markovian graph is really an abbreviation where
  each bidirected arc stands for two directed arcs emanating from a hidden common cause."
* SP06, p. 3: "The induced graph G of a causal model M contains a node for every element
  in V, a directed edge between nodes X and Y if f_Y possibly uses the values of X directly
  to determine the value of Y, and a bidirected edge between nodes X and Y if f_X and f_Y
  both possibly use the value of some variable in U to determine their respective values.
  In this paper we consider recursive causal models, those models which induce acyclic
  graphs."
* Pearl09, p. 105: "It is important to note that, in path diagrams, causal assumptions are
  encoded not in the links but, rather, in the missing links. An arrow merely indicates the
  possibility of causal connection, the strength of which remains to be determined (from
  data); a missing arrow represents a claim of zero influence, while a missing double arrow
  represents a claim of zero covariance."

### R3.3 The semi-Markovian assumptions

Used in: R3.

* SP08, p. 1944: "Furthermore, we make two additional assumptions in this paper. The first
  is that P(u) = ∏_{u_i∈u} P(u_i), and each U_i ∈ U is used in at most two functions in
  F.¹ The second is that all induced graphs must be acyclic. Models in which these two
  assumptions hold are called recursive semi-Markovian."
* SP08, p. 1944, footnote 1: "Our results are generalizable to other P(u) distributions
  which may not have such a simple form, but which can be represented by a set of
  bidirected arcs in such a way that whenever two sets of U variables are d-separated from
  each other, they are marginally independent. However, the exact conditions under which
  this graphical representation is valid are beyond the scope of this paper."
* Pearl09, p. 110: "Markovian, that is, the graph is acyclic (i.e., containing no directed
  cycles) and all the error terms are jointly independent. Non-Markovian models, such as
  those involving correlated errors (resulting from unmeasured confounders), permit
  identification only under certain conditions".

### R3.4 The probability of an event

Used in: R3.

* SP08, p. 1944: "Consider a conjunction of events γ = y¹_{x¹} ∧ ... ∧ y^k_{x^k}. If all
  the subscripts x^i are the same and equal to x, γ is simply a set of assignments of values
  to variables in M_x, and P(γ) = P_x(y¹, ..., y^k). [...] Formally,
  P(γ) = ∑_{u | u ⊨ γ} P(u), where u ⊨ γ is taken to mean that each variable assignment in
  γ holds true in the corresponding submodel of M when the exogenous variables U assume
  values u."
* SP06, p. 7 (proof of Lemma 4): "We know that P(y) = ∑_{Y(u)=y} P(u). Fix u such that
  Y(u) = y. [...] We also know u renders M deterministic."

### R3.5 The submodel M_x and do(x)

Used in: R3.

* SP08, p. 1944: "The simplest change that is possible for causal mechanisms of a variable
  set X would be one that removes the mechanisms entirely and sets X to a specific value x.
  This change, denoted by do(x) (Pearl, 2000), is called an intervention. An intervention
  do(x) applied to a model M results in a submodel M_x. [...] For any given u, the effect
  of do(x) on a set of variables Y will be represented by counterfactual variables Y_x(u),
  where Y ∈ Y. As U varies, the counterfactuals Y_x(u) will vary as well, and their
  interventional distribution, denoted by P(y|do(x)) or P_x(y) will be used to define the
  effect of x on Y. We will denote the event “variable Y attains value y in M_x” by the
  shorthand y_x."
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
  them by a constant X = x, while keeping the rest of the model unchanged. For example, to
  emulate an intervention do(x_0) that holds X constant (at X = x_0) in model M of
  Fig. 2(a), we replace the equation for x in Eq. (5) with x = x_0, and obtain a new model,
  M_{x_0}, z = f_Z(u_Z), x = x_0, y = f_Y(x, u_Y) (6)".
* Pearl09, p. 108, eq. (7): "In general, we can formally define the post-intervention
  distribution by the equation:
  P_M(y|do(x)) ≜ P_{M_x}(y)   (7)
  In words: In the framework of model M, the post-intervention distribution of outcome Y is
  defined as the probability that model M_x assigns to each outcome level Y = y."
* Pearl09, p. 108: "all these measures can be obtained from the controlled distribution
  function P(Y = y|do(x)) = ∑_z P(z, y|do(x))".

### R3.6 Conditional interventional distributions

Used in: R3 (and R4).

* SP08, p. 1953: "We close this section by considering identification of conditional
  effects of the form P(y|do(x), z) which are defined to be equal to
  P(y, z|do(x))/P(z|do(x))."
* SP06, p. 3: "Finally, because P_x(y|z) = P_x(y, z)/P_x(z), we must make sure that
  P_x(z) > 0."

### R3.7 Factorization (Pearl09 eq. (15))

Used in: R3.

* Pearl09, p. 110, Theorem 1 (The Causal Markov Condition): "Any distribution generated by
  a Markovian model M can be factorized as:
  P(v_1, v_2, ..., v_n) = ∏_i P(v_i|pa_i)   (15)
  where V_1, V_2, ..., V_n are the endogenous variables in M, and pa_i are (values of) the
  endogenous “parents” of V_i in the causal diagram associated with M."
* SP08, pp. 1945–1946: "the probability distribution over V and U in a causal model can be
  represented as a product of factors, such that each observable node has a factor
  corresponding to its conditional distribution given the values of its parents in the
  graph. In other words, P(v, u) = ∏_i P(x_i|pa(x_i)_G)."
* SP06, p. 3: "In any causal model there is a relationship between its induced graph G and
  P, where P(x_1, ..., x_n) = ∏_i P(x_i|pa*(X_i)_G), and Pa*(.)_G also includes unobservable
  parents [Pearl, 2000]."
* RERS, Suppl. p. 2, Definition A.1: "A distribution p(x_V) is said to be Markov relative
  to a DAG G if p(x_V) = ∏_{v∈V} p(x_v | x_{pa_G(v)}). (A.1)"

### R3.8 Truncated factorization (Pearl09 eq. (17))

Used in: R3.

* Pearl09, p. 111, Corollary 1 (Truncated factorization): "For any Markovian model, the
  distribution generated by an intervention do(X = x_0) on a set X of endogenous variables
  is given by the truncated factorization
  P(v_1, v_2, ..., v_k|do(x_0)) = ∏_{i|V_i∉X} P(v_i|pa_i) |_{x=x_0}   (17)
  where P(v_i|pa_i) are the pre-intervention conditional probabilities."
* Pearl09, p. 111: "Corollary 1 instructs us to remove from the product of Eq. (15) all
  factors associated with the intervened variables (members of set X). This follows from
  the fact that the post-intervention model is Markovian as well, hence, following
  Theorem 1, it must generate a distribution that is factorized according to the modified
  graph, yielding the truncated product of Corollary 1."
* RERS, p. 364, eq. (29): "Specifically, for a DAG G with vertices V, and any A ⊆ V, the
  causal model for G defines the kernel resulting from intervention on x_A to be
  p(x_{V\A} | do_G(x_A)) ≡ ∏_{v∈V\A} p(x_v | x_{pa_G(v)}). (29)
  This is known as the g-formula, truncated factorization or manipulated distribution."

### R3.9 Hidden-variable DAG and latent projection (RERS)

Used in: R3 (graphs with latent vertices; used again in R6).

* RERS, p. 344 (Section 2.1): "Given a DAG G with vertex set V ∪̇ L where L is the set of
  latent variables, we associate with it a mixed graph, denoted G(V), via the standard
  operation of latent projection σ_L (Pearl and Verma, 1991) [...]. Here and elsewhere, we
  use standard ∪̇ notation when we wish to emphasize that the sets in the union are
  disjoint. The latent projection G(V) = σ_L(G(V ∪̇ L)) represents the set of d-separation
  relations holding among the variables in V in G."
* RERS, p. 344, Proposition 1: "Let G be a DAG with vertex set V ∪̇ L. For disjoint
  subsets A, B, C ⊆ V (where C may be empty), A is d-separated from B given C in G if and
  only if A is m-separated from B given C in G(V)."
* RERS, Suppl. p. 3, Definition A.2 (latent projection): "Let G be an ADMG with vertex set
  V ∪̇ L where the vertices in V are observed, those in L are latent and ∪̇ indicates a
  disjoint union. The latent projection G(V) is a directed mixed graph with vertex set V,
  where for every pair of distinct vertices a, b ∈ V:
  (i) G(V) contains an edge a → b if there is a directed path a →···→ b on which every
  non-endpoint vertex is in L.
  (ii) G(V) contains an edge a ↔ b if there exists a path between a and b such that the
  non-endpoints are all non-colliders in L, and such that the edge adjacent to a and the
  edge adjacent to b both have arrowheads at those vertices. For example, a ↔···→ b."
* RERS, Suppl. p. 1: "A directed mixed graph G(V) is a graph with a set of vertices V, and
  a set of edges E which are each either directed (→) or bidirected (↔)."
* RERS, Suppl. p. 2: "An acyclic directed mixed graph (ADMG) is a mixed graph containing no
  directed cycles."
* RERS, p. 365 (Section 4.3): "The problem may be formalized by considering a latent
  projection ADMG G(V) in place of the original causal DAG with hidden variables,
  G(L ∪ V)."

---

## R4. Identifiability

### R4.1 Identifiability (Pearl09 Def. 2)

Used in: R4.

* Pearl09, p. 109: "of “has a unique solution” does not directly apply to causal
  quantities such as Q(M) = P(y|do(x)) which have no distinct parametric signature, and are
  defined procedurally by simulating an intervention in a causal model M (7)."
* Pearl09, p. 109, Definition 2 (Identifiability (Pearl, 2000a, p. 77)): "A quantity Q(M)
  is identifiable, given a set of assumptions A, if for any two models M_1 and M_2 that
  satisfy A, we have
  P(M_1) = P(M_1) [sic] ⇒ Q(M_1) = Q(M_2)   (10)
  In words, the details of M_1 and M_2 do not matter; what matters is that the assumptions
  in A (e.g., those encoded in the diagram) would constrain the variability of those
  details in such a way that equality of P's would entail equality of Q's. When this
  happens, Q depends on P only, and should therefore be expressible in terms of the
  parameters of P."

### R4.2 Identifiability (SP08 Def. 2)

Used in: R4.

* SP08, p. 1945, Definition 2 (identifiability): "Consider a class of models M with a
  description T, and objects φ and θ computable from each model. We say that φ is
  θ-identified in T if φ is uniquely computable from θ in any M ∈ M. In this case all models
  in M which agree on θ will also agree on φ.
  If φ is θ-identifiable in T, we write T, θ ⊢_id φ. Otherwise, we write T, θ ⊬_id φ."
* SP08, p. 1945, Corollary 3: "Let T be a description of a class of models M. Assume there
  exist M¹, M² ∈ M that share objects θ, while φ in M¹ is different from φ in M². Then
  T, θ ⊬_id φ."
* SP08, p. 1945: "In our context, the objects φ, θ are probability distributions derived
  from the PCM, where θ represents available information, while φ represents the quantity
  of interest. The description T is a specification of the properties shared all causal
  models under consideration, or, in other words, the set of assumptions we wish to impose
  on those models. Since we chose causal graphs as a language for specifying assumptions, T
  corresponds to a given graph."
* SP06, p. 3, Definition 2 (Causal Effect Identifiability): "The causal effect of an
  action do(x) on a set of variables Y in a given context z such that Y, X, Z are disjoint
  is said to be identifiable from P in G if P_x(y|z) is (uniquely) computable from P in any
  causal model which induces G."

### R4.3 Positivity

Used in: R4.

* SP08, p. 1962: "IDC did not have an equivalent line, since we can assume P(v) is
  positive. The problem with counterfactual distributions is there is no simple way to
  prevent non-positive distributions spanning multiple worlds from arising, even if the
  original P(v) was positive—hence the explicit check."
* SP08, p. 1967 (Appendix A): "In the proofs presented here, we will construct the
  distributions which make up our set of premises to be positive. This is because
  non-positive distributions present a number of technical difficulties, for instance
  d-separation and independence are not related in a straightforward way in such
  distributions, and conditional distributions may not be defined."
* SP06, pp. 2–3: "Sometimes it is assumed P(V) is a positive distribution. In this paper
  we do not make this assumption. Thus, we must make sure that for every distribution
  P(W|Z) that we consider, P(Z) is positive. This can be achieved by making sure to sum
  over events with positive probability only, and by only considering observations with
  positive probability. Furthermore, for any action do(x) that we consider, it must be the
  case that P(x|Pa(X)_G \ X) > 0 otherwise the distribution P_x(V) is not well defined
  [Pearl, 2000]."

### R4.4 The bow graph is not identifiable (SP08 Theorem 10 and its proof)

Used in: R4 (and R6).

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
* SP06, p. 3, Lemma 1: "Let X, Y, Z be sets of variables. Assume there exist two causal
  models M¹ and M² with the same induced graph G such that P¹(V) = P²(V),
  P¹(x|Pa(X)_G \ X) > 0, P¹_x(z) > 0, P²_x(z) > 0, and P¹_x(Y|z) ≠ P²_x(Y|z). Then
  P_x(y|z) is not identifiable in G."

---

## R5. Back-door and front-door

### R5.1 Back-door paths

Used in: R5.

* Pearl09, p. 114, in Definition 3: "all “back-door” paths from X to Y, namely all paths
  that end with an arrow pointing to X."
* SP08, p. 1947: "A path connecting X and Y which begins with an arrow pointing to X is
  called a back-door path from X, while a path beginning with an arrow pointing away from X
  is called a front-door path from X."
* SP06, p. 3: "A d-connected path starting from a node X with an arrow pointing to X is
  called a back-door path from X."

### R5.2 The back-door criterion (Pearl09 Def. 3)

Used in: R5.

* Pearl09, p. 114, Definition 3 (Admissible sets – the back-door criterion): "A set S is
  admissible (or “sufficient”) for adjustment if two conditions hold:
  1. No element of S is a descendant of X
  2. The elements of S “block” all “back-door” paths from X to Y, namely all paths that end
  with an arrow pointing to X.
  In this criterion, “blocking” is interpreted as in Definition 1."
* SP08, pp. 1948–1949: "If we can find a set Z that blocks all back-door paths from X to
  Y, we obtain the following: P(y|do(x)) = ∑_z P(y|z, do(x))P(z|do(x)). The term
  P(y|z, do(x)) is reduced to P(y|z, x) since the influence flow from X to Y is blocked by
  Z. However, the act of adjusting for Z introduced a new effect we must compute,
  corresponding to the term P(z|do(x)). If it so happens that no variable in Z is a
  descendant of X, we can reduce this term to P(z) using the intuitive argument that acting
  on effects should not influence causes, or a more formal appeal to rule 3 of do-calculus.
  Computing effects in this way is always possible if we can find a set Z blocking all
  back-door paths which contains no descendants of X. This is known as the back-door
  criterion (Pearl, 1993a, 2000). Figs. 2 (c) and (d) show some graphs where the node z
  satisfies the back-door criterion with respect to P(y|do(x)), which means P(y|do(x)) is
  identifiable."

### R5.3 The back-door (adjustment) formula

Used in: R5.

* Pearl09, p. 115: "In general, for multivalued variables X and Y, finding a sufficient
  set S permits us to write
  P(Y = y|do(X = x), S = s) = P(Y = y|X = x, S = s)
  and
  P(Y = y|do(X = x)) = ∑_s P(Y = y|X = x, S = s)P(S = s)   (25)
  Since all factors on the right hand side of the equation are estimable (e.g., by
  regression) from the pre-interventional data, the causal effect can likewise be estimated
  from such data without bias."
* Pearl09, p. 113, eq. (24): "In general, it can be shown (Pearl, 2000a, p. 73) that,
  whenever the graph is Markovian the post-interventional distribution
  P(Y = y|do(X = x)) is given by the following expression:
  P(Y = y|do(X = x)) = ∑_t P(y|t, x)P(t)   (24)
  where T is the set of direct causes of X (also called “parents”) in the graph."

### R5.4 Back-door examples (Pearl09 Fig. 4)

Used in: R5.

* Pearl09, p. 114, Fig. 4 ("Markovian model illustrating the back-door criterion. Error
  terms are not shown explicitly."), edges as drawn: Z_1 → W_1, W_1 → X, Z_1 → Z_3,
  Z_2 → Z_3, Z_2 → W_2, Z_3 → X, Z_3 → Y, W_2 → Y, X → W_3, W_3 → Y.
* Pearl09, p. 114: "For example, the set S = {Z_3} blocks the path
  X ← W_1 ← Z_1 → Z_3 → Y, because the arrow-emitting node Z_3 is in S. However, the set
  S = {Z_3} does not block the path X ← W_1 ← Z_1 → Z_3 ← Z_2 → W_2 → Y, because none of
  the arrow-emitting nodes, Z_1 and Z_2, is in S, and the collision node Z_3 is not outside
  S.
  Based on this criterion we see, for example, that the sets {Z_1, Z_2, Z_3}, {Z_1, Z_3},
  {W_1, Z_3}, and {W_2, Z_3}, each is sufficient for adjustment, because each blocks all
  back-door paths between X and Y. The set {Z_3}, however, is not sufficient for adjustment
  because, as explained above, it does not block the path
  X ← W_1 ← Z_1 → Z_3 ← Z_2 → W_2 → Y."
* Pearl09, p. 115: "These two expressions are guaranteed to be equal whenever S is a
  sufficient set, such as {Z_1, Z_3} or {Z_2, Z_3} in Fig. 4."
* Pearl09, p. 112, eq. (18) (Fig. 3, "Markovian model illustrating the derivation of the
  causal effect of X on Y, Eq. (20)"): "P(x, z_1, z_2, z_3, y) =
  P(z_1)P(z_2)P(z_3|z_1, z_2)P(x|z_1, z_3)P(y|z_2, z_3, x) (18)", and eq. (20):
  "P(y|do(x_0)) = ∑_{z_1,z_2,z_3} P(z_1)P(z_2)P(z_3|z_1, z_2)P(y|z_2, z_3, x_0) (20)".
* Pearl09, p. 113, eq. (23): "P(y|do(x_0)) = ∑_{z_1,z_3} P(z_1)P(z_3|z_1)P(y|z_1, z_3, x_0)
  (23) which means that we need only adjust for Z_1 and Z_3 without ever measuring Z_2."

### R5.5 The front-door criterion and formula

Used in: R5.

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
* Pearl09, p. 116: "For example, if W_3 is the only observed covariate in the model of
  Fig. 4, then there exists no sufficient set for adjustment (because no set of observed
  covariates can block the paths from X to Y through Z_3), yet P(y|do(x)) can be estimated
  in two steps; first we estimate P(w_3|do(x)) = P(w_3|x) (by virtue of the fact that there
  exists no unblocked back-door path from X to W_3), second we estimate P(y|do(w_3)) (since
  X constitutes a sufficient set for the effect of W_3 on Y) and, finally, we combine the
  two effects together and obtain
  P(y|do(x)) = ∑_{w_3} P(w_3|do(x))P(y|do(w_3))   (26)
  In this example, the variable W_3 acts as a “mediating instrumental variable” (Pearl,
  1993b; Chalak and White, 2006)."
* Pearl09 has no definition named "front-door"; the passage above (p. 116) is its only
  front-door derivation.

---

## R6. The ID algorithm

### R6.1 Induced subgraphs, G \ X, G_{X̄}

Used in: R6.

* SP08, p. 1947: "We denote G_X to be the subgraph of G containing all vertices in X, and
  edges between these vertices, while the set of vertices in a given graph G is given by
  ver(G). As a shorthand, we denote G_{ver(G)\ver(G′)} as G \ G′ or G \ X, if X = ver(G′),
  and G′ is a subgraph of G."
* SP08, p. 1947: "and G_{X̄,Y̲} stands for a directed graph obtained from G by removing all
  incoming arrows to X and all outgoing arrows from Y."
* SP08, p. 1947: "in other words M_x induces G_{X̄}."
* SP06, p. 2: "Finally, following [Pearl, 2000], we will denote G_{X̄Y̲} to be an edge
  subgraph of G where all incoming arrows into X and all outgoing arrows from Y are
  deleted."
* RERS, Suppl. p. 2: "For any T ⊂ V, the induced subgraph G_T of G contains the vertex set
  T, and the subset of edges in E that have both endpoints in T."

### R6.2 Confounded paths, C-components, C(G)

Used in: R6.

* SP08, p. 1947, Definition 8 (confounded path): "A path where all directed arrowheads
  point at observable nodes, and never away from observable nodes is called a confounded
  path."
* SP08, p. 1947: "The graph in Fig. 1 (g) contains a confounded path from Z_1 to Z_2."
* SP08, p. 1947, Definition 9 (c-component): "A graph G where any pair of observable nodes
  is connected by a confounded path is called a c-component (confounded component)."
* SP08, p. 1948: "Graphs in Fig. 1 (a), (d), (e), (f), and (h) are c-components. Some
  graphs contain multiple c-components, for example the graph in Fig. 1 (b) has two
  maximal c-components: {Y}, and {X, Z}. We will denote the set of maximal c-components of
  a given graph G by C(G). The importance of c-components stems from the fact that that the
  observational distribution P(v) can be expressed as a product of factors P_{v\s}(s),
  where each s is a set of nodes forming a c-component. This important property is known
  as c-component factorization".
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
* SP08, p. 1969, Lemma 33 (c-component factorization): "Let M be a causal model with graph
  G. Let y, x be value assignments. Let C(G \ X) = {S_1, ..., S_k}. Then
  P_x(y) = ∑_{v\(y∪x)} ∏_i P_{v\s_i}(s_i)."

### R6.3 Topological ordering

Used in: R6.

* RERS, p. 344: "An ordering ≺ of nodes in G is said to be topological if for any pair of
  vertices a, b, if a ≺ b, then a ∉ de_G(b); note that this implies that if a ≺ b then
  a ≠ b. We define the set pre_{G,≺}(b) ≡ {a | a ≺ b}."
* SP08, p. 1952 (caption of Fig. 4): "V_π^{(i−1)} is the set of nodes preceding V_i in some
  topological ordering π in G."

### R6.4 The ID algorithm (SP08 Fig. 4)

Used in: R6.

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
* SP08, p. 1951: "The first line merely asserts that if no action has been taken, the
  effect on Y is just the marginal of the observational distribution P(v) on Y. The second
  line states that if we are interested in the effect on Y, it is sufficient to restrict
  our attention on the parts of the model ancestral to Y. [...] Line 3 forces an action on
  any node where such an action would have no effect on Y—assuming we already acted on X."
* SP08, p. 1952: "Line 4 is the key line of the algorithm, it decomposes the problem into a
  set of smaller problems using the key property of c-component factorization of causal
  models. If the entire graph is a single C-component already, further problem
  decomposition is impossible, and we must provide base cases. ID has three base cases.
  Line 5 fails because it finds two C-components, the graph G itself, and a subgraph S that
  does not contain any X nodes. [...] Line 6 asserts that if there are no bidirected arcs
  from X to the other nodes in the current subproblem under consideration, then we can
  replace acting on X by conditioning, and thus solve the subproblem. Line 7 is the most
  complex case where X is partitioned into two sets, W which contain bidirected arcs into
  other nodes in the subproblem, and Z which do not. In this situation, identifying
  P(y|do(x)) from P(v) is equivalent to identifying P(y|do(w)) from P(V|do(z)), since
  P(y|do(x)) = P(y|do(w), do(z)). But the term P(V|do(z)) is identifiable using the
  previous base case, so we can consider the subproblem of identifying P(y|do(w))."

### R6.5 Results stated about ID

Used in: R6.

* SP08, p. 1953: "Theorem 18 ID is complete."
* SP08, p. 1953, Theorem 19 (hedge criterion): "P(v), G ⊬_id P(y|do(x)) if and only if G
  contains a hedge for some P(y′|do(x′)), where y′ ⊆ y, x′ ⊆ x."
* SP08, p. 1970, Theorem 38 (soundness): "Whenever ID returns an expression for P_x(y), it
  is correct."
* SP08, p. 1953: "As mentioned earlier, whenever the algorithm fails at line 5, it is
  possible to recover a hedge from the C-components S and G considered for the subproblem
  where the failure occurs. In fact, it can be shown that this hedge implies the
  non-identifiability of the original query with which the algorithm was invoked".

### R6.6 Stated answers on the figures

Used in: R6. Edges as drawn in the figures (→ solid arrow, ↔ dashed bidirected arc).

* SP08, p. 1946, Figure 1, caption "Causal graphs where P(y|do(x)) is not identifiable":
  * (a) X → Y, X ↔ Y (the bow arc graph, p. 1949);
  * (b) X → Z, Z → Y, X ↔ Z;
  * (c) X → Y, X → Z, Z → Y, X ↔ Z;
  * (d) X → Y, Z → Y, X ↔ Z, Z ↔ Y;
  * (e) Z → X, X → Y, X ↔ Z, Z ↔ Y;
  * (f) X → Z, Z → Y, X ↔ Y, Z ↔ Y;
  * (g) X → Z_1, Z_1 → Y, Z_2 → Y, X ↔ Z_2, Z_1 ↔ Z_2;
  * (h) Z → X, X → W, W → Y, Z ↔ X, Z ↔ W, Z ↔ Y, X ↔ Y.
* SP08, p. 1948, Figure 2, caption "Causal graphs admitting identifiable effect
  P(y|do(x))":
  * (a) X → Y;
  * (b) X → Y, X → Z, Z → Y, Z ↔ Y;
  * (c) Z → X, Z → Y, X → Y, Z ↔ Y;
  * (d) Z → X, Z → Y, X → Y, X ↔ Z;
  * (e) X → Z, Z → Y, X ↔ Y (the front-door graph, p. 1949);
  * (f) X → Z_1, X → Y, Z_1 → Y, Z_1 → Z_2, Z_2 → Y, X ↔ Z_2, Z_1 ↔ Y;
  * (g) Z_2 → X, X → Z_1, Z_2 → Z_1, Z_2 → Z_3, Z_1 → Y, Z_3 → Y, X ↔ Z_2, X ↔ Z_3,
    X ↔ Y, Z_2 ↔ Y.
* SP08, p. 1948: "Specifically, whenever all d-connected paths from X to Y are front-door
  from X, the causal effect P(y|do(x)) is equal to P(y|x). In graphs shown in Fig. 2 (a)
  and (b) causal effect P(y|do(x)) has this property."
* SP08, p. 1949: "While the failure of these two criteria does not imply
  non-identification, in fact the effect P(y|do(x)) is identifiable in Fig. 2 (f), (g)
  despite this failure".
* SP08, p. 1951, Figure 3, caption "(a) A graph hedge-less for P(y|do(x)). (b) A graph
  containing a hedge for P(y|do(x))":
  * (a) W_1 → X, X → Y_1, W_2 → Y_2, W_1 ↔ Y_1, W_1 ↔ W_2, X ↔ W_2, W_1 ↔ Y_2;
  * (b) the edges of (a) and W_1 → W_2.
* SP08, p. 1950: "Specifically, we later prove that P(y1, y2|do(x)) in the graph in
  Fig. 3 (a) is identifiable." p. 1951: "The graph in Fig. 3 (b) contains a hedge for
  P(y1, y2|do(x))."
* SP08, pp. 1952–1953 (ID on Fig. 3 (a)): "We give an example of the operation of the
  algorithm by identifying P_x(y_1, y_2) from P(v) in the graph shown in in Fig. 3 (a).
  Since G = G_{An({Y_1,Y_2})}, C(G \ {X}) = {G} [sic], and W = {W_1}, we invoke line 3 and
  attempt to identify P_{x,w}(y_1, y_2). Now C(G \ {X, W}) = {Y_1, W_2 → Y_2}, so we invoke
  line 4. Thus the original problem reduces to identifying
  ∑_{w_2} P_{x,w_1,w_2,y_2}(y_1)P_{w,x,y_1}(w_2, y_2). Solving for the second expression, we
  trigger line 2, noting that we can ignore nodes which are not ancestors of W_2 and Y_2,
  which means P_{w,x,y_1}(w_2, y_2) = P(w_2, y_2). Solving for the first expression, we
  first trigger line 2 also, obtaining P_{x,w_1,w_2,y_2}(y_1) = P_{x,w}(y_1). The
  corresponding G is shown in Fig. 5 (a). Next, we trigger line 7, reducing the problem to
  computing P_w(y_1) from P(Y_1|X, W_1)P(W_1). The corresponding G is shown in Fig. 5 (b).
  Finally, we trigger line 2, obtaining P_w(y_1) = ∑_{w_1} P(y_1|x, w_1)P(w_1). Putting
  everything together, we obtain:
  P_x(y_1, y_2) = ∑_{w_2} P(y_1, w_2) [sic] ∑_{w_1} P(y_1|x, w_1)P(w_1)."
* SP08, p. 1953, Figure 5, caption "Subgraphs of G used for identifying P_x(y_1, y_2)":
  (a) W_1 → X, X → Y_1, W_1 ↔ Y_1; (b) W_1 ↔ Y_1.
* SP08, p. 1954, Figure 6, caption "(a) Causal graph with an identifiable conditional
  effect P(y|do(x), z). (b) Causal graph with a non-identifiable conditional effect
  P(y|do(x), z).": (a) X → Z, Z → Y, X ↔ Z; (b) X → Z, Y → Z, X ↔ Z.
* SP08, p. 1953: "P(y|do(x)) is not identifiable in the graph shown in Fig. 6 (a), while it
  is identifiable in the graph shown in Fig. 6 (b). Conditioning reverses the situation.
  In Fig. 6 (a), conditioning on Z renders Y independent of any changes to X, making
  P_x(y|z) equal to P(y|z). On the other hand, in Fig. 6 (b), conditioning on Z makes X and
  Y dependent, resulting in P_x(y|z) becoming non-identifiable."
* SP06, pp. 1–2, Figure 1 ("(a) Graph G. (b) Graph G′."; the same graphs as SP08
  Fig. 6 (a), (b)): "Here P_x(y) is not identifiable in G in Fig. 1 (a), but identifiable
  and equal to P(y) in G′ in Fig. 1 (b)."
* SP08, p. 1949: "Theorem 12 Let G be a Y-rooted C-tree. Let X be any subset of observable
  nodes in G which does not contain Y. Then P(v), G ⊬_id P(y|do(x))." and p. 1949: "The
  graphs in Fig. 1 (a), (d), (e), (f), and (h) are Y-rooted C-trees."
* Pearl09, p. 110: "Causal analysis in graphical models begins with the realization that
  all causal effects are identifiable whenever the model is Markovian".
