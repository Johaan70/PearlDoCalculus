# Definitions of the Rocq formalization

For every concept that units R2–R8 state: where its source text is (the section of
`SOURCES.md`, with paper and page, or the section of `CORPUS.md` for the corpus checker of
R7–R8), and the Rocq definition that states it (file and name). Units R2–R6 state the
theory; R7 and R8 add the corpus checker, whose fast computations are proved equal to the
definitions of R2–R6 and to R3's probabilities. The last section, "Readings taken",
records each ambiguous sentence of the sources, the reading taken, and why; all readings
are settled (R9 pass, "Status of the readings" below).

## Index

| concept | file and Rocq name(s) | readings |
|---|---|---|
| graph with latent vertices, DAG | `Graph.v`: `graph`, `observed`, `adjacent`, `acyclic` | 36 |
| parents, children | `Graph.v`: `pa`, `ch` | — |
| ancestors, descendants (reflexive) | `Graph.v`: `ancestor`, `an`, `de`, `an_set`, `de_set`, `ancestorP` | 3, 4 |
| paths, directed paths | `Graph.v`: `directed_path`; `DSep.v`: `steps_ok`, `simple_path` | 5, 37 |
| colliders, non-colliders | `DSep.v`: `node`, `interior`, `collider` | 6 |
| blocking, d-separation | `DSep.v`: `blocks`, `dsep_vertices`, `disjoint3`, `blocks_all`, `dsep`, `dconnected`; `DSepCheck.v`: `dsepb`, `dsepP` | 4, 6, 7, 8, 38, 39, 78 |
| probabilistic causal model on a graph | `Model.v`: `pcm`, `assignment`, `background`, `Pu`, `step`, `sol` | 9, 10, 40, 42 |
| semi-Markovian assumptions, hidden-variable DAG | `Model.v`: `latent_exogenous`, `latent_background` | 11, 12, 27, 40 |
| probability of an event, observed law | `Model.v`: `prob`, `joint`, `observed_law`; `DepFun.v`: `agree`, `upd` | 13, 41 |
| submodel M_x, do(x), P_x(y) | `Model.v`: `do_mech`, `submodel`, `Pdo` | 14, 44, 46 |
| conditional (interventional) distribution | `Model.v`: `cond`, `Pdo_cond` | 15 |
| factorization eq. (15), truncated eq. (17) | `Model.v`: `kernel`; `Factorization.v`: `factorization`, `kernel_cond`, `truncated_factorization` | 16, 43, 45 |
| identifiability | `Identifiable.v`: `Identifiable`, `same_observed_values`, `vcast`, `corresp` | 1, 2, 17, 47 |
| positivity | `Identifiable.v`: `positive_law` | 18 |
| the bow is not identifiable | `Bow.v`: `bow`, `bow_model`, `bow_not_identifiable` | 19, 48 |
| back-door path, back-door criterion | `Criteria.v`: `backdoor_path`, `backdoor_blocked`, `backdoor_criterion` | 20, 21 |
| back-door formula | `BackDoor.v`: `bdG`, `backdoor_formula`; `Adjustment.v` | 21, 49, 50, 51 |
| front-door criterion and formula | `Criteria.v`: `intercepts`, `frontdoor_criterion`, `frontdoor_blocked`; `FrontDoor.v`: `fdG`, `frontdoor_formula`; `FrontDoorReadings.v`: `fdG_literal_backdoor`, `fd2_frontdoor`, `fd2_not_frontdoor_paths` | 22, 23, 49, 50, 51 |
| the front-door effect is identifiable | `FrontDoorId.v`: `frontdoor_identifiable`; `Transport.v` | 47, 52 |
| mixed graph, induced subgraph, G \ X, G_{X̄} | `MixedGraph.v`: `mgraph`, `rin`, `diff`, `bar` | 24, 53 |
| latent projection | `MixedGraph.v`: `projection`, `observed_of` | 54 |
| ancestors in a subgraph | `MixedGraph.v`: `closure`, `An`, `AnP` | 3, 24 |
| c-components, C(G) | `MixedGraph.v`: `sib`, `district`, `C`, `districtP`, `CP` | 25, 56 |
| topological ordering | not formalized | 32 |
| the ID algorithm, lines 1–7, and the check | `IdAlgorithm.v`: `id_step`, `ID`, `id_check`, `latent_exogenousb`, `id_case_check`; `IdLine5.v`: `C_single`, `line5_test` | 26, 28–32, 53, 55, 56, 58, 79 |
| ID on the papers' figures | `IdExamples.v`: `fig1_id`, `fig2_id`, `fig3a_id`, `fig3b_id`, `fig6_id`, `fig3a_lines`; `IdReadings.v`: `bow_k1`, `fig3a_C`, `fig3a_arc_lines` | 26, 33, 34, 57 |
| fast d-separation and ID checks | `Reach.v`, `DSepFast.v`: `dsepf`, `dsepfP`; `IdFast.v`: `id_case_fastE` | 59, 60, 61 |
| corpus graphs, format and checker | `CorpusGraph.v`: `cgraph`; `CorpusFormat.v`; `CorpusCheck.v`: `corpus_failures`, `corpus_ok` | 62–66 |
| field operations of the formula check | `FormulaSem.v`: `fops`; `FormulaQ.v`: `Qops`; `FormulaR.v`: `Rops` | 67, 69 |
| corpus models, M_x, P_x(w) | `FormulaSem.v`: `cm_of`, `cval`, `csol`, `PuF`, `px_def`; `FormulaLink.v`: `cpcm`, `px_def_Pdo` | 68–71 |
| value of a formula | `FormulaSem.v`: `feval`, `free_vs`, `dpt`; `VTree.v`; `FormulaFast.v`: `dpt_spec`, `model_eval_spec` | 72, 77 |
| the check of the formula cases | `FormulaSem.v`: `model_eval`; `CorpusCheck.v`: `formula_entry`, `formula_details` | 72–76 |

## R2. Graphs and d-separation

### Directed acyclic graph

* Source: `SOURCES.md` R2.1 (RERS Suppl. pp. 1–2; Pearl09 p. 110; SP08 p. 1944).
  Reading 36.
* Rocq: `theories/Graph.v`: `graph` (record: `edge : rel 'I_n`, `latent : {set 'I_n}`),
  `observed`, `adjacent`, `acyclic` (no directed cycle: no simple directed path
  v → ··· → w with an edge w → v; a loop v → v is the case of the one-vertex path).
  Lemmas `acyclic_irrefl`, `acyclic_asym`, `adjacent_neq`.

### Parents and children

* Source: `SOURCES.md` R2.2 (Pearl09 p. 105; RERS Suppl. p. 1; SP08 p. 1947).
* Rocq: `theories/Graph.v`: `pa G v`, `ch G v`.

### Ancestors and descendants

* Source: `SOURCES.md` R2.3 (RERS Suppl. pp. 1–2, p. 344; SP08 p. 1947; SP06 p. 2).
  Readings 3, 4.
* Rocq: `theories/Graph.v`: `ancestor G a d` (MathComp's `connect` of `edge G`,
  reflexive), `an G v`, `de G v`, and for sets `an_set G A`, `de_set G A`; theorem
  `ancestorP` (RERS's sentence: `a = d` or a directed path from a to d, `directed_path`);
  `in_an`, `in_de`.

### Paths and directed paths

* Source: `SOURCES.md` R2.4 (Pearl09 p. 105; SP08 p. 1945; RERS Suppl. p. 1). Readings
  5, 37.
* Rocq: `theories/Graph.v`: `directed_path G a d p`. `theories/DSep.v`: a path from x is a
  list of steps `(d, v)` (d = true: the edge u → v from the previous vertex u; d = false:
  u ← v); `steps_ok`, `simple_path G x y p` (at least one step, every step an edge, the
  vertices x, v_1, ..., v_k pairwise distinct, v_k = y).

### Colliders and non-colliders

* Source: `SOURCES.md` R2.5 (Pearl09 p. 106; RERS Suppl. p. 2). Reading 6.
* Rocq: `theories/DSep.v`: `node` (an interior vertex with the arrowheads the edges before
  and after it have at it), `interior p`, `collider t`; a non-collider ("arrow-emitting
  node") is an interior node with `~~ collider t`.

### Blocking and d-separation

* Source: `SOURCES.md` R2.6 (Pearl09 Def. 1, p. 106). Readings 4, 6.
* Rocq: `theories/DSep.v`: `blocks G S p` (clause (i) or clause (ii), each a `has` over
  the interior nodes), `dsep_vertices G x y S`. Sanity theorems, for every graph:
  `adjacent_dconnected`; `chain_dconnected`, `chain_dsep`; `fork_dconnected`,
  `fork_dsep`; `collider_dsep`, `collider_dconnected`, `collider_dconnected_given_b`,
  `collider_dconnected_given_child` (reading 38); helpers `uniq3`, `disjoint3_set1`,
  `disjoint3_set11` (distinct vertices give pairwise disjoint singletons).

### d-separation of sets

* Source: `SOURCES.md` R2.7 (SP08 Def. 4, p. 1945; SP06 Def. 1, p. 3; RERS Suppl.
  pp. 2–3); for disjointness RERS p. 344, Proposition 1, RERS p. 351, Def. 13, and SP06
  Def. 2, p. 3. Readings 7, 8, 78.
* Rocq: `theories/DSep.v`: `disjoint3 X Y S` (X, Y, S pairwise disjoint, MathComp's
  `[disjoint _ & _]`), `blocks_all G X Y S` (every path between a vertex of X and a
  vertex of Y is blocked), `dsep G X Y S` (`disjoint3 X Y S` and `blocks_all G X Y S`),
  `dconnected G X Y S` (`disjoint3 X Y S` and not `blocks_all G X Y S`, SP08 p. 1945);
  `dconnected_dsep` (for disjoint sets, d-connection is the negation of d-separation),
  `overlap_neither` (sets that overlap are neither, reading 78).
  `theories/DSepCheck.v`: the computable check `dsepb G xs ys ss` (sets as sequences:
  `disjoint3b`, from `disjointb`, tests the disjointness, `disjoint_seqE`,
  `disjoint3_seqE`; `blocks_allb` enumerates all step lists of fewer than n steps:
  `verts`, `seqs`, `steps`; the computable blocking `blocksb` and ancestors `ancb`) and
  the reflection lemmas `blocks_allP` and
  `dsepP : reflect (dsep G [set x in xs] [set y in ys] [set s in ss]) (dsepb G xs ys ss)`,
  with `ancb_ancestor` for the computable ancestors (reading 39); `dconnected_seq`
  (d-connection from the check).
  `theories/DSepExamples.v`: the check on the chain, fork and colliders by `vm_compute`
  (graphs `chain3`, `fork3`, `collider3`, `collider4`, built by `graph_of` from edge
  lists; vertex names `t0`–`t2`, `f0`–`f3`); `overlap_check`,
  `overlap_neither_collider3` (in the collider, {0} blocks the only path from 0 to 2,
  but {0}, {2} given {0} are neither d-separated nor d-connected).

## R3. Causal models, interventions, factorization

### Probabilistic causal model

* Source: `SOURCES.md` R3.1 (SP08 Def. 1, p. 1943; SP08 p. 1944; Pearl09 p. 107; SP06
  p. 2). Readings 9, 10, 11, 12, 40, 42.
* Rocq: `theories/Model.v`: the record `pcm R G` (fields `value` and `value_inhabited`:
  the finite, nonempty value set of each vertex; `bg`, `bg_law`, `bg_law_ge0`,
  `bg_law_sum1`: the background variable of each vertex with its law; `mech`: the
  function f_v of the values of all vertices and of the background value of v;
  `mech_local`: f_v reads only the parents of v); notations `assignment M` (a value of
  V ∪ L) and `background M` (a value u of U); `Pu M u` (P(u) = ∏ P(u_i)); the solution
  `sol M u` (n rounds of `step` from `default_assignment`, built with `default_of`).
  Theorems `sol_eq` (it solves the equations), `sol_unique` (the only solution),
  `sol_local` (its value at v depends only on the backgrounds of the ancestors of v),
  all for acyclic G.

### Causal diagram of a model (a model on a graph)

* Source: `SOURCES.md` R3.2 (SP08 p. 1944, p. 1946; SP06 p. 3; Pearl09 p. 105).
  Reading 10.
* Rocq: `theories/Model.v`: a model on G is a `pcm R G`; its field `mech_local` says that
  each f_v depends only on the values of the parents of v in G, which need not all be
  used (reading 10).

### Semi-Markovian assumptions

* Source: `SOURCES.md` R3.3 (SP08 p. 1944 and footnote 1; Pearl09 p. 110). Reading 11.
* Rocq: `theories/Model.v`: the independence P(u) = ∏ P(u_i) is the definition of `Pu`;
  acyclicity is the hypothesis `acyclic G` of the theorems that need it; "used in at most
  two functions" is not imposed (reading 11).

### Hidden-variable DAG; latent vertices and SP08's U

* Source: `SOURCES.md` R3.9 (RERS p. 344, Suppl. pp. 1–3, p. 365). Readings 11, 12, 27.
* Relation to SP08's U (fixed in R3; see "Status of the readings"): the graph is a DAG on
  the vertices `'I_n` with a set L of latent vertices. Latent vertices have no parents
  (`latent_exogenous G`); they are the shared background variables U of SP08 Def. 1,
  each with its own law, mutually independent (SP08 p. 1944, P(u) = ∏ P(u_i)). The
  observed vertices are SP08's V. Each observed vertex also has a private background
  variable of its own, which is not a vertex of the graph (Pearl09 pp. 112, 114: "Error
  terms are not shown explicitly"). In the Rocq model every vertex, latent or observed,
  has a private background variable, and a latent vertex without parents takes the value
  f_l(u_l) of its own background only (reading 40): its value is a background variable,
  with the image law. A latent vertex with children a and b is the bidirected arc a ↔ b
  of SP08's semi-Markovian graph (SP08 p. 1946); with more children it stands for the
  arcs between each pair (RERS Suppl. p. 3, Def. A.2 (ii)).
* Rocq: `theories/Model.v`: `latent_exogenous G` (every latent vertex has no parent),
  lemma `latent_background` (the mechanism of such a vertex reads only its background).
  R3's theorems hold for every acyclic graph; R4 assumes `latent_exogenous` of its
  graphs, and R5's front-door graph satisfies it (`fdG_latent_exogenous`).

### Probability of an event; the observed law

* Source: `SOURCES.md` R3.4 (SP08 p. 1944; SP06 p. 7). Readings 13, 41.
* Rocq: `theories/Model.v`: `prob M W w` (P(γ) for γ the event "W = w": the sum of P(u)
  over the u whose solution agrees with w on W; `agree` is in `theories/DepFun.v`),
  `joint M a` (W = all vertices), `observed_law M a` (W = the observed vertices).
  Theorems: `prob_marginal` (P(W = w) is the sum of the joint law over the assignments
  that agree with w on W), `prob_agree` (only the values on W are read), `prob_set0`,
  `Pu_sum1`, `joint_sum1` (the joint law sums to 1), `joint_ge0`, `prob_marginal_sub`
  (a marginal of a marginal is the smaller marginal).

### Submodel M_x and do(x)

* Source: `SOURCES.md` R3.5 (SP08 p. 1944, p. 1947; SP06 p. 3; Pearl09 pp. 107–108,
  eq. (7)). Readings 14, 44, 46.
* Rocq: `theories/Model.v`: `do_mech`, `submodel M X x` (M_x: the function of each vertex
  of X replaced by the constant from x), `Pdo M X x Y y` (P_x(y) = P_{M_x}(Y = y),
  Pearl09 eq. (7)). Theorems: `prob_submodel0` (do(∅) changes nothing),
  `prob_submodel_in` (under do(X = x), X = x has probability 1), `sol_submodel_in`.

### Conditional interventional distribution

* Source: `SOURCES.md` R3.6 (SP08 p. 1953; SP06 p. 3). Reading 15.
* Rocq: `theories/Model.v`: `cond M Y Z a` (P(y | z) = P(y, z) / P(z), with y and z read
  off one assignment a), `Pdo_cond M X x Y Z a` (P(y | do(x), z) = P_x(y, z) / P_x(z)).

### Factorization (theorem)

* Source: `SOURCES.md` R3.7 (Pearl09 Theorem 1, eq. (15), p. 110; SP08 pp. 1945–1946;
  SP06 p. 3; RERS Suppl. p. 2). Readings 16, 43.
* Rocq: `theories/Model.v`: `kernel M v a` (the probability that f_v, fed with the parent
  values in a and its background variable, outputs a v). `theories/Factorization.v`:
  theorems `factorization` (eq. (15): the joint law of all vertices is the product of
  the kernels, for acyclic G), `prob_parents_kernel` (P(v_i, pa_i) = kernel ·
  P(pa_i), for every assignment), `kernel_cond` (the kernel is the conditional
  probability P(v_i | pa_i) computed from the joint law wherever P(pa_i) ≠ 0), and the
  lemma `indep_bg` (the background of v is independent of every event that does not
  read it). `theories/DepFun.v`: `sum_dffun_prod` (sum of a product over all
  assignments, the distributivity behind eq. (15)).

### Truncated factorization (theorem)

* Source: `SOURCES.md` R3.8 (Pearl09 Corollary 1, eq. (17), p. 111; RERS eq. (29),
  p. 364). Readings 16, 45.
* Rocq: `theories/Factorization.v`: `kernel_submodel` (in M_x the kernel of a vertex of
  X is the indicator of its value, the others are unchanged), theorem
  `truncated_factorization` (eq. (17): the joint law of M_x at a is the product of the
  kernels of M of the vertices outside X if a agrees with x on X, and 0 otherwise),
  corollary `truncated_factorization_agree`.

## R4. Identifiability

### Identifiable

* Source: `SOURCES.md` R4.1 (Pearl09 Def. 2, p. 109), R4.2 (SP08 Def. 2 and Corollary 3,
  p. 1945; SP06 Def. 2, p. 3). Readings 1, 2, 17, 18, 47.
* Rocq: `theories/Identifiable.v`: `Identifiable R G X Y` (for an acyclic G whose latent
  vertices have no parents, and X, Y sets of observed vertices: any two models on G with
  positive observed laws, equal observed value sets and equal observed laws have equal
  P_x(y) for all x and y); `same_observed_values M1 M2` (one equality of finite types
  `value M1 v = value M2 v` per observed vertex), `vcast` (a value carried along such an
  equality), `corresp E a1 a2` (two assignments with corresponding observed values).
  Sanity theorem `observed_law_identifiable` (without intervention, the law of all the
  observed vertices is identifiable).

### Positivity

* Source: `SOURCES.md` R4.3 (SP08 p. 1962, p. 1967; SP06 pp. 2–3). Reading 18.
* Rocq: `theories/Identifiable.v`: `positive_law M` (P(v) > 0 for every assignment to the
  observed vertices: `0 < observed_law M a` for every assignment a).

### The bow graph is not identifiable

* Source: `SOURCES.md` R4.4 (SP08 Theorem 10, p. 1949, proof p. 1967; SP06 Lemma 1,
  p. 3). Readings 19, 48.
* Rocq: `theories/Bow.v`: the graph `bow` on 'I_3 (`vU` latent, `vX`, `vY`; edges
  U → X, U → Y, X → Y, `bow_edge`), `acyclic_rank` (a graph whose edges increase the
  vertex number is acyclic), theorems `bow_acyclic`, `bow_latent_exogenous`; the models
  `bow_model R k` (k = true: SP08's M¹, k = false: M², both made positive; functions
  `bow_mech`, every background variable a fair coin with law `half`), with theorems
  `bow_same_observed_law` (P¹(X, Y) = P²(X, Y)), `bow_positive` (both observed laws are
  positive), `bow_effects_differ` (P¹_x(Y = 0) < P²_x(Y = 0), for every x) and
  `bow_not_identifiable` (`~ Identifiable R bow [set vX] [set vY]`, for every number
  field R).

## R5. Back-door and front-door

### Back-door path

* Source: `SOURCES.md` R5.1 (Pearl09 p. 114; SP08 p. 1947; SP06 p. 3). Reading 20.
* Rocq: `theories/Criteria.v`: `into_start p` (the first step of p is (false, v), the
  edge x ← v), `backdoor_path G x y p` (a path from x to y whose edge at x points into
  x); `out_of_start`, `frontdoor_path G x y p` (SP08's front-door path, first edge
  x → v); `backdoor_path_simple`, `frontdoor_path_simple`.

### Back-door criterion

* Source: `SOURCES.md` R5.2 (Pearl09 Def. 3, p. 114; SP08 pp. 1948–1949). Readings 20,
  21.
* Rocq: `theories/Criteria.v`: `backdoor_blocked G X Y S` (S blocks every back-door path
  from a vertex of X to a vertex of Y, blocking of DSep.v), `backdoor_criterion G X Y S`
  (X, Y, S pairwise disjoint, `disjoint3 X Y S`; S ⊆ observed vertices, S ∩ De(X) = ∅,
  and `backdoor_blocked G X Y S`);
  `de_set_disjoint` (condition 1 from the ancestor relation). Computable check
  `paths_blockedb P G xs ys ss` (every candidate path with property P is blocked, by
  enumeration as in DSepCheck.v) with the reflection lemmas `paths_blockedP`,
  `backdoor_blockedP`; `set_seq1`, `set_seq0`.
  `theories/BackDoor.v`: `bdG_backdoor` ({Z} satisfies the criterion relative to (X, Y)
  in the back-door graph, by `vm_compute` of the checks; the disjointness by
  `disjoint3_set1`), `bdG_empty_not_backdoor` (the
  empty set does not).

### Back-door (adjustment) formula (theorem)

* Source: `SOURCES.md` R5.3 (Pearl09 eq. (25), p. 115; eq. (24), p. 113), R5.4
  (Pearl09 Fig. 4, pp. 114–115). Readings 21, 49, 50, 51.
* Rocq: `theories/BackDoor.v`: the graph `bdG` on 'I_3 (Z = `bZ` = 0, X = `bX` = 1,
  Y = `bY` = 2, edges Z → X, Z → Y, X → Y, `bd_edge`, no latent vertex), `bdG_acyclic`;
  theorem `backdoor_formula`: for every number field R, every model M on `bdG` with
  `positive_law M` and every assignment a,
  `Pdo M [set bX] a [set bY] a = ∑_(z : value M bZ) cond M [set bY] [set bX; bZ]
  (upd a bZ z) * prob M [set bZ] (upd a bZ z)`, i.e. P_x(y) = ∑_z P(y | x, z) P(z);
  corollary `backdoor_formula_xy` (x and y given by two assignments).
  `theories/Adjustment.v` (general lemmas, for every graph): `sum_peel`, `sum_agree1`
  (sums over the values of vertices, reading 41), `kernel_local`, `kernel_off`,
  `kernel_sum1` (a kernel is a law on the values of its vertex), `sum_kernel1`,
  `positive_prob` (under a positive law every event on observed vertices has positive
  probability), `Pdo_truncated` (P_x(y) as a sum of truncated products, eq. (17)),
  `Pdo_agree` (P_x(y) reads x only on X and y only on Y), `div_cancel`, `sum_le_sub`,
  `agree_sub`.
* Scope: the formulas are proved on the two graphs only (the brief's item 5). The
  general theorem "S satisfies the back-door criterion, hence eq. (25) holds" for every
  graph would need the global Markov property (d-separation implies conditional
  independence), which R2–R5 do not prove.

### Front-door criterion and formula (theorem)

* Source: `SOURCES.md` R5.5 (SP08 p. 1949; Pearl09 eq. (26), p. 116), R6.6 (SP08
  Fig. 2 (e), p. 1948). Readings 22, 23, 49, 50, 51.
* Rocq: `theories/Criteria.v`: `intercepts G X Y Z` (every directed path from X to Y has
  a vertex in Z), `frontdoor_criterion G X Y Z` (reading 22: X, Y, Z pairwise disjoint,
  `disjoint3 X Y Z`; Z ⊆ observed vertices, `intercepts G X Y Z`,
  `backdoor_blocked G X Z set0`, `backdoor_blocked G Z Y X`),
  `frontdoor_blocked G X Y Z` (SP08's first condition read literally: Z blocks every
  front-door path from X to Y); computable `interceptb` with `interceptP`, and
  `frontdoor_blockedP`.
  `theories/FrontDoor.v`: the graph `fdG` on 'I_4 (U = `fU` = 0 latent, X = `fX` = 1,
  Z = `fZ` = 2, Y = `fY` = 3; edges U → X, U → Y, X → Z, Z → Y, `fd_edge`), `fdG_acyclic`,
  `fdG_latent_exogenous`; `fdG_frontdoor` ({Z} satisfies the front-door criterion),
  `fdG_frontdoor_paths` ({Z} also blocks every front-door path from X to Y),
  `fdG_no_backdoor` (no set satisfies the back-door criterion relative to (X, Y): the
  path X ← U → Y runs through the latent U only); theorem `frontdoor_formula`: for every
  number field R, every model M on `fdG` with `positive_law M` and every assignment a,
  `Pdo M [set fX] a [set fY] a = ∑_(z : value M fZ) cond M [set fZ] [set fX] (upd a fZ z)
  * (∑_(x' : value M fX) cond M [set fY] [set fZ; fX] (upd (upd a fZ z) fX x') *
  prob M [set fX] (upd (upd a fZ z) fX x'))`, i.e.
  P_x(y) = ∑_z P(z | x) ∑_{x'} P(y | z, x') P(x'); the value sets of U and of the
  background variables are arbitrary; corollary `frontdoor_formula_xy`. Helpers:
  `fdS`, `fdT` (the two sums over the values of U), `fd_prob_obs`, `fd_prob_ZX`,
  `fd_cond_YZX`, `fd_sum_x`, `fd_Pdo`.
  `theories/FrontDoorReadings.v` (V4 response 4, the examples of reading 22, by
  `vm_compute`): `fdG_literal_backdoor` (Fig. 2 (e) has the back-door path
  X ← U → Y ← Z from X to Z); the graph `fd2G` (`cgraph` of `fd2_edges`, `fd2_latent`;
  vertices `tU`, `tX1`, `tX2`, `tZ`, `tY`), `fd2_ok`, `fd2G_acyclic`,
  `fd2G_latent_exogenous`; theorems `fd2_frontdoor` ({Z} satisfies the criterion
  relative to ({X_1, X_2}, {Y})), `fd2_not_frontdoor_paths` (but does not block every
  front-door path), `fd2_id` (ID identifies the effect); helper `set_seq2`.

### The front-door effect is identifiable (theorem, R5b)

* Source: `SOURCES.md` R4.1 (Pearl09 Def. 2, p. 109: "Q depends on P only, and should
  therefore be expressible in terms of the parameters of P"), R5.5 (SP08 p. 1949:
  "Whenever these three conditions hold, the effect of X on Y is identifiable").
  Readings 47, 49, 51, 52.
* Rocq: `theories/FrontDoorId.v`: theorem `frontdoor_identifiable`
  (`Identifiable R fdG [set fX] [set fY]`, for every number field R), derived from
  `frontdoor_formula`; helpers `fd_Pdo_upd` (P_x(y) read off one assignment),
  `fd_identifiable_at` (the two P_x(y) agree at corresponding assignments).
  `theories/Transport.v` (general lemmas, for every graph): `same_observed_law E` (R4's
  hypothesis on the laws, `observed_law M1 a1 = observed_law M2 a2` at corresponding
  assignments, given a name), `same_observed_values_sym`, `corresp_sym`, `corresp_upd`
  (updating an observed vertex with corresponding values), `transport E a2 b1` (the
  assignment of M2 corresponding to b1 on the observed vertices, equal to a2 on the
  latent ones) with `transport_obs`, `transport_lat`, `transport_agree`, `transport_K`,
  `transport_KV`; theorems `sum_reindex` (a sum reindexed along two maps inverse on the
  two domains), `sum_corresp` (a sum over the values of observed vertices is the same in
  both models), `prob_corresp` (equal observed laws give equal marginals P(w) on observed
  sets, at corresponding assignments), `cond_corresp` (and equal conditionals P(y | z));
  `sum_vcast` (a sum over a value set carried along E), `vcastK`, `vcastKV`.

## R6. The ID algorithm

R6 works on vertices that are natural numbers and on sets that are lists (`seq nat`), not
on R2's graphs over `'I_n`: everything must reduce under `vm_compute`, and the corpus
(`CORPUS.md`, section 4) gives its graphs and sets in that form (reading 39 for the same
choice in R2's check). The definitions are stated with reflection lemmas against the
papers' sentences.

### Induced subgraph, G \ X, G_{X̄}

* Source: `SOURCES.md` R6.1 (SP08 p. 1947; SP06 p. 2; RERS Suppl. p. 2). Readings 24, 53.
* Rocq: `theories/MixedGraph.v`: `mgraph` (a directed mixed graph: `dir G a b` is
  a → b, `bi G a b` is a ↔ b; RERS Suppl. p. 1); an induced subgraph G_V is the pair
  (G, V) (reading 53), its edges `rin V r` (both ends in V); `diff V X` (V \ X, so
  G \ X is (G, `diff V X`)); `bar G X` (G_{X̄}: the arrows into X removed, and the arcs
  at X, reading 24).

### Latent projection (the mixed graph of a corpus graph)

* Source: `SOURCES.md` R3.9 (RERS p. 344; Def. A.2, Suppl. p. 3); `CORPUS.md` section 2.
  Reading 54.
* Rocq: `theories/MixedGraph.v`: `projection es L` (a → b for each edge between observed
  vertices, a ↔ b for distinct observed vertices with a common latent parent),
  `observed_of n L` (the observed vertices 0 ≤ v < n, v ∉ L).

### Ancestors in a subgraph

* Source: `SOURCES.md` R2.3 and R6.1 (RERS Suppl. pp. 1–2, p. 344; SP08 p. 1947,
  p. 1952). Readings 3, 24.
* Rocq: `theories/MixedGraph.v`: `An G V Y` (An(Y)_{G_V}, computed by `closure`; `walk`
  is `reach` without distinct vertices, a helper);
  theorem `AnP`: a ∈ `An G V Y` exactly when a = y or there is a directed path
  a → ··· → y in G_V with distinct vertices, for some y ∈ Y (`reach`, RERS's sentence).
  The general computation: `closure V r S` iterates `cl_step` |V| times; theorem
  `closureP` (it is the set of vertices of V that reach S along r inside V, by a path
  with distinct vertices); helpers `iter_filter`, `iter_walk`, `walk_iter`, `iter_leq`,
  `walk_reach` (a walk shortens to a path, MathComp's `shortenP`), `closure_size`.

### C-components and C(G)

* Source: `SOURCES.md` R6.2 (SP08 Defs. 8–9, p. 1947, p. 1948; SP06 Def. 3, p. 3; RERS
  Def. 3, p. 346, Suppl. p. 2). Readings 25, 56.
* Rocq: `theories/MixedGraph.v`: `sib G` (a ↔ b in either order, RERS's sibling);
  `district G V v` (the district of v in G_V, RERS Suppl. p. 2), theorem `districtP`
  (a is in it exactly when a bidirected path with distinct vertices in G_V joins a to v,
  or a = v); theorem `district_eq` (a vertex of the district of v has the same
  district: the districts partition V); `C G V` (C(G_V): the districts of the vertices
  of V, each listed once), theorem `CP` (S ∈ C(G_V) exactly when S is the district of a
  vertex of V); `C_in`, `C_size`, theorem `C_proper` (with two c-components or more, none
  is all of V), `C_lt`. The general forms: `ccomps`, `closure1_eq`, `ccomps_proper`.

### Topological ordering

* Source: `SOURCES.md` R6.3 (RERS p. 344; SP08 p. 1952). Reading 32.
* Rocq: not formalized. The order π occurs only in the expressions that lines 6 and 7
  return; the ID check returns a Boolean, so it never uses π (reading 32).

### The ID check (SP08 Fig. 4, lines 1–7)

* Source: `SOURCES.md` R6.4 (SP08 Fig. 4, p. 1952, and pp. 1951–1952; SP06 Fig. 2,
  p. 4), R6.5 (SP08 Theorems 18, 19, p. 1953; Theorem 38, p. 1970). Readings 26, 28,
  29, 30, 31, 32, 53, 55, 56, 58.
* Rocq: `theories/IdAlgorithm.v`: `outcome` (`Returns`, `Fails`, `Calls` of the
  recursive calls (V', X', Y'), each standing for ID(y', x', P', G_{V'})); `id_step G V X
  Y` (one step of ID on G_V: the line of Fig. 4 that applies, and its outcome, lines 1–7
  in order; `W_of` is W of line 3, `S_of` the S of "C(G \ X) = {S}", `above` and
  `S'_of` the S′ of line 7); `all_some` (line 4: every call returns; `defined` says
  that a result is not `None`); `ID k G V X Y`
  (the recursion, with fuel k: `Some true` when ID returns an expression, `Some false`
  when it throws FAIL, `None` only when the fuel runs out); `ID_lines` (the lines that
  fire, a trace); `mu V X = |V|² + |V \ X|` (the measure); `fuel V = |V|² + |V| + 1`;
  `id_check G V X Y` (`ID (fuel V) G V X Y == Some true`); `latent_exogenousb es L` (no
  edge of es ends in a latent vertex: no latent vertex has a parent); `id_case_check g X
  Y` (the check on a corpus graph g = (n, edges, latent), `CORPUS.md` section 4, of type
  `option bool`: `None` when `latent_exogenousb` fails, the input rejected, since
  `projection` is then not the latent projection; otherwise `Some` of `id_check` on
  `projection` and `observed_of`; reading 79), `id_case_checkE` (its unfolding),
  `id_case_check_rejected` (it is `None` exactly when a latent vertex has a parent).
  Theorems: `id_step_dec` (every recursive call
  decreases `mu`), `ID_total` (with fuel above `mu V X`, ID returns or fails),
  `ID_terminates` (the fuel of `id_check` suffices), `id_check_false` (a false check is a
  FAIL at line 5, not a lack of fuel). Helpers: `mu_lt_size`, `mu_line3`, `mu_line4`,
  `mu_line7`, `count_lt`, `count_lt_size`, `count_le`.
  `theories/IdLine5.v` (V4 response 5, the test of line 5 against "C(G) = {G}",
  reading 56): `district_self` (a vertex is in its district), theorems `C_nonempty`
  (C(G_V) is empty only when V is), `C_single` (a single c-component has exactly the
  vertices of V), `line5_test` (on a nonempty V, `size (C G V) <= 1` is
  `size (C G V) == 1`), `line5_empty` (on V = ∅ with X nonempty, line 5 fires).

### Examples from the figures

* Source: `SOURCES.md` R6.6 (SP08 Figs. 1, 2, 3, 5, 6, pp. 1946–1954; SP06 Fig. 1,
  pp. 1–2). Readings 33, 34, 57.
* Rocq: `theories/IdExamples.v`, by `vm_compute`, each graph in the corpus format with a
  latent vertex per bidirected arc (type `cgraph`, a local name; graphs `fig1a`–`fig1h`,
  `fig2a`–`fig2g`, `fig3a`, `fig3b`, `fig6a`, `fig6b`, `bd_graph`; `G3a`, `V3a` the mixed
  graph and observed vertices of Fig. 3 (a)): `bow_id` (Fig. 1 (a), false; p. 1946,
  Theorem 10 p. 1949); `fig1_id` (all eight graphs of Fig. 1, false; p. 1946);
  `frontdoor_id` (Fig. 2 (e), true; pp. 1948–1949); `fig2_id` (all seven graphs of Fig. 2,
  true; p. 1948, p. 1949 for (f), (g)); `backdoor_id` (R5's back-door graph, true; Pearl09
  p. 115); `fig3a_id` (Fig. 3 (a), P(y1, y2 | do(x)), true; p. 1950, pp. 1952–1953);
  `fig3b_id` (Fig. 3 (b), false; p. 1951); `fig6_id` (Fig. 6 (a) false, (b) true;
  p. 1953); the run on Fig. 3 (a): `fig3a_lines` (the lines 3, 4, 2, 7, 2, 1, 2, 1, 2, 6),
  `fig3a_line3` (the first step, line 3 with W = {W1}), `fig5a_line7` (on Fig. 5 (a),
  line 7 with S′ = {W1, Y1}). Every computed answer agrees with the paper's statement; the
  trace differs from the paper's text in one c-component (reading 57).
  `theories/IdReadings.v` (V4 response 6, the examples of readings 26, 33 and 57, by
  `vm_compute`): `G1a`, `V1a` (the bow's mixed graph and observed vertices), theorem
  `bow_k1` (on the bow C(G \ {X}) has one element, ID fails at line 5, and line 4 read
  for k = 1 would call ID on its own input); `fig3a_C` (C(G \ {X}) and C(G) of Fig. 3 (a)
  each have one element); `fig3a_C_XW1` (C(G \ {X, W1}) has three); `fig3a_arc`,
  `G3a_arc`, `fig3a_arc_V` (Fig. 3 (a) with an arc W2 ↔ Y2), `fig3a_arc_lines` (there
  C(G \ {X, W1}) = {{Y1}, {W2, Y2}}, the trace is the paper's, and ID answers true).

## R7. The corpus checker (d-separation and ID cases)

R7 checks the corpus of `CORPUS.md` (format version 2) against the definitions of R2 and
R6. R2's check `dsepb` enumerates every list of steps, too slow for graphs of 7 to 12
vertices, and R6's `id_case_check` recomputes the same sets many times; R7 adds faster
computations of the same answers and proves them equal to R2's and R6's, so that the
checker's answers are those of the reviewed definitions.

### Computation helpers

* Source: none (an implementation choice for `vm_compute`). Reading 59.
* Rocq: `theories/Reach.v`: `iter_fix f k x` (MathComp's `iter k f x`, stopping at a
  fixpoint), theorem `iter_fixE`; `reach_to A r B` (the elements of a finite type,
  listed in A, from which r reaches the list B), theorem `reach_toP` (against MathComp's
  `connect`); helpers `rstep`, `iter_sound`, `iter_leq`, `iter_path`.

### Fast d-separation check

* Source: `SOURCES.md` R2.5–R2.7 (Pearl09 Def. 1, p. 106; SP08 Def. 4, p. 1945; RERS
  Suppl. pp. 2–3). Readings 4, 5, 59, 60.
* Rocq: `theories/DSepFast.v`: `op Dp Sp t` (an interior node is open: a collider in Dp,
  a non-collider not in Sp); `ow`, `topen` (every interior node of a walk is open);
  theorem `topen_blocks` (with Dp the ancestors of S and Sp = S, a walk is open exactly
  when S does not block it in the sense of Pearl09 Def. 1, `blocks`); `bb G Dp Sp` (the
  search relation on states (h, v): the walk has reached v, with an arrowhead at v when h
  is true); `anc_of G ss` (the ancestors of ss, `anc_ofP`); `dsepf G xs ys ss` (no first
  step from a vertex of xs reaches a state at a vertex of ys); theorem `shorten_top` (an
  open walk between distinct vertices shortens to an open path, reading 60); theorem
  `dsepfP` (`dsepf` reflects R2's `dsep`, for every graph); theorem `dsepf_dsepb` (it
  equals R2's `dsepb`); `dsepf` tests the disjointness of the three sets first
  (`disjoint3b`), and `blocks_all_relP` states that the search alone decides
  `blocks_all`; `acyclicb`, theorem `acyclicbP` (it reflects Graph.v's
  `acyclic`). Helpers: `ow_cat`, `ow_interior`, `topenE`, `split_at`, `descend`,
  `junction`, `ow_join`, `shorten_ctx`, `path_bb`, `open_reach`, `reach_open`,
  `op_gen`, `op_blocks`; the parts of the search `first_ok`, `goal_states`, `from_ok`,
  `dsep_core`, `dsep_rel`, `bbl`, and `no_back` (no edge back into a vertex from its
  descendants, for `acyclicb`).

### Corpus graphs

* Source: `CORPUS.md` sections 2–3 (RERS p. 344). Readings 63, 64.
* Rocq: `theories/CorpusGraph.v`: `cgraph n es L` (the R2 graph on 'I_n of a corpus graph,
  its edges tabulated once by `adj_table` and read by `adj_rel`), theorem `cgraph_edge`
  (its edge relation is membership in es); `ords n s` (a corpus vertex set as a list of
  'I_n); `corpus_dsep`, theorem `corpus_dsepP` (it reflects R2's `dsep` on `cgraph`, with
  the sets {v | v ∈ X} and so on); `corpus_acyclic`, theorem `corpus_acyclicP`.

### Fast ID check

* Source: `SOURCES.md` R6.4 (SP08 Fig. 4, p. 1952). Reading 61.
* Rocq: `theories/IdFast.v`: `rtable`, `rlookup`, `fast_mgraph` (the relations
  tabulated), `closure_f` (`closure` stopping at its fixpoint, `closure_fE`), `An_f`,
  `C_f`, `id_step_f` (R6's `id_step`, each set computed once), `ID_f`; theorems
  `id_step_fE`, `ID_fE` (equal to R6's `id_step` and `ID` on a graph with the same
  relations), `id_case_fastE` (`id_case_fast` equals R6's `id_case_check`, rejection
  included).

### Corpus format and checker

* Source: `CORPUS.md` sections 1–6 (format version 2). Readings 62–66.
* Rocq: `theories/CorpusFormat.v`: `graph`, `dsep_case`, `id_case`, `rational`,
  `model`, `formula` (constructors `fOne`, `fP`, `fMul`, `fDiv`, `fSum`),
  `formula_case` (the shapes of `CORPUS.md` section 6). `theories/CorpusCheck.v`:
  `vset_ok` (a vertex set), `edge_lt`, `disjoint_sets`, `graph_ok` (a well-formed graph,
  n ≤ 12 included; its condition on latent vertices is IdAlgorithm.v's
  `latent_exogenousb`), `dsep_ok`, `id_ok` (well-formed cases at a position),
  `dsep_answer`, `id_answer` (the computed answers; `id_answer` is an `option bool`,
  `None` for a rejected graph, and the failure entry records `odflt false` of it), `dsep_entry`, `id_entry`, `formula_entry`; the
  projections of the tuples `graph_n`, `graph_edges`, `graph_latent`, `graph_okb`,
  `dsep_id`, ..., `dsep_expected`, `id_id`, ..., `id_expected`; the failure entries
  (notation `failure`) with `entry_key`, `entry_keys`, `entry_reason`; the lists per
  kind `dsep_fails`, `id_fails`, `formula_fails`; `header_fails`,
  `corpus_failures` (the failure list: entries (kind, number, reason, expected, computed)
  in case order, kinds 0, 1, 2, then the header as kind 3; the list
  of ID cases is the parameter `ics`, since `is` is a keyword of Rocq), `failures_ok`,
  `corpus_ok` (the pass rule). Theorems: `dsep_answerP` (the d-separation answer reflects
  R2's `dsep`), `dsep_answer_dsepb` (it equals R2's `dsepb`), `id_answer_check` (the ID
  answer equals R6's `id_case_check`), `graph_ok_acyclic`, `latent_exogenousbP`
  (`latent_exogenousb` reflects R3's `latent_exogenous` on `cgraph`, for edges between
  vertices below n), `graph_ok_accepted` (a well-formed graph satisfies R3's
  `latent_exogenous` and is accepted by `id_case_check`), `id_ok_accepted` (the answer of
  a well-formed ID case is never `None`), `corpus_ok_dsep`, `corpus_ok_id` (in a passing
  corpus every case that is not a control is well-formed and its computed answer is its
  expected answer, for ID cases `Some` of it), `corpus_ok_header` (a passing corpus
  has version 2 and the right counts). `rocq/corpus/Run.v` (not in `_CoqProject`) runs
  the checker on the exported `CorpusData.v`, under the logical path `PearlCorpus`.

### Sample corpus

* Source: Pearl09 pp. 106, 114–115 (`SOURCES.md` R2.5, R2.6, R5.4); SP08 Figs. 1, 2, 3,
  6 (`SOURCES.md` R6.6); `CORPUS.md` section 7.
* Rocq: `theories/CorpusSample.v`: 27 d-separation and 22 ID cases in the file format
  (module `Sample`), with two negative controls (d-separation case 4, ID case 12), by
  `vm_compute`: `sample_failures` (the failures are exactly the two controls),
  `sample_ok`, `sample_flipped_not_ok` (one more wrong answer fails: `flip_dsep`,
  `flipped_dsep`), `malformed_dsep_failures`, `malformed_id_failures` (`malformed_dsep`,
  `malformed_id`: one malformed case per condition, each reported malformed),
  `malformed_not_ok` (malformed cases never pass, even as controls), `header_failures`
  (a wrong version and wrong counts are reported; since R8 the formula case there meets
  a zero denominator, section R8 below). Since R8 the sample has 6 formula cases and a
  third control (formula case 3): `corpus_counts` is (27, 22, 6), `corpus_controls` is
  [(0, 4); (1, 12); (2, 3)]. Since V4 response 3, `latent_parent_rejected`: on
  `latent_parent_graph` (X → L → Y and X ← U → Y, L and U latent, so the latent L has the
  parent X) the ID entry point answers `None` (`id_case_check` and `id_case_fast`), the
  graph is not well-formed, an ID case on it is reported as malformed, and the
  unguarded `id_check` on `projection` would answer "identifiable", although the latent
  projection of the graph is the bow (reading 79).

## R8. The formula cases

R8 checks the formula cases of `CORPUS.md` (sections 5.1–5.4, as amended for R8): for
every model of a case, all values x of X, y of Y and w of the other free vertices of the
formula, the value of the formula equals P_x(y). The semantics is written once, as
computable code over a record of field operations; the corpus check runs it over Stdlib's
rationals `Q`, and the proofs run the same code over a MathComp number field R, where the
computed P_x(w) is proved equal to R3's `Pdo` of the model seen as an R3 model.

### Field operations

* Source: `CORPUS.md` section 1 ("A rational is a pair (num, den)"), section 5.3
  ("Division by zero gives 0 [...] Arithmetic is exact (rational)"). Readings 67, 69.
* Rocq: `theories/FormulaSem.v`: `fops F` (zero, one, sum, product, quotient, test for
  zero, equality, and the quotient of two binary naturals `frat`), `fsum`, `fprod`,
  `lawval` (a corpus rational in F), `sumN`, `prodN`. `theories/FormulaQ.v`: `Qops` (the
  rationals, every result in lowest terms by `Qred`), `q_pair` (a rational as
  (numerator, denominator) in lowest terms). `theories/FormulaR.v`: `Rops R` (a MathComp
  number field), `toR` (a binary natural in R), `ratR` (a corpus rational in R); theorems
  `ratR_wt` (each rational of a law is its weight over the least common denominator),
  `law_sum1` (a law that passes `law_ok` sums to exactly 1 in R); helpers `toR_add`,
  `toR_mul`, `toR_sum`, `toR_prod`, `toR_eq0`, `toR_gt0`, `fsumR`, `fprodR`, `fratR`,
  `lawvalR`, `law_den_div`, `law_den_neq0`, `law_den_R0`, `sum_ord_iota`,
  `prod_ord_iota`, `div_div_same`. `theories/FormulaQ.v` also defines `Q0`, `Q1`, and
  the integers of the printed details: `qnum`, `znum`, `z_of_nat`.

### Models and their solutions

* Source: SP08 Def. 1, p. 1943 (the model; "⋃F is a function from U to V"); SP08
  p. 1944 ("P(u) = ∏_{u_i∈u} P(u_i)", "P(γ) = ∑_{u | u ⊨ γ} P(u)"); SP06 p. 3 and
  Pearl09 pp. 107–108 (the submodel M_x); Pearl09 eq. (7), p. 108 (P_x(y)); `CORPUS.md`
  section 5.2. Readings 68–71.
* Rocq: `theories/FormulaSem.v`: `assigns cs` (all value lists in mixed-radix order),
  `mr` (the mixed-radix index), `upd_env`, `restr`, `agreel`, `cv`, `cards`, `clamp`,
  `N1` (the binary 1), `parents`, `observed_vs`, `law_den`, `law_wt`, `law_wts`,
  `law_ok` (a well-formed law: its length, positive denominators, weights summing to the
  least common denominator),
  `chk`, `topo_ok` (a topological order), `kahn_round`, `kahn`, `cmodel` and `cm_of` (a
  corpus model prepared for computation: parents, tables, laws, the common denominator D
  of the background law, the order, and the background assignments with their weights),
  `pars`, `tabv`, `ccards` (the parents, table and cardinalities read from a `cmodel`),
  `bgcards` (the background assignments: a value for each latent vertex), `cval` (the
  value of a vertex in M_x from its parents' values), `one_pass`, `jstep`, `csol` (the
  solution of M_x), `PuF` (P(u)), `px_def` (P_x(w), the direct definition), and the
  shortcut: `omask`, `ins`, `aggregate`, `ptab` (the observed parts of the solutions of
  M_x with their weights, equal solutions merged), `wq`, `px_fast`, `pmemo`, `ptab_of`
  (the tables of every do-set, computed once), `marg` (the marginal of such a table on a
  vertex list, as a value tree), `model_positive` (P(v) > 0 for every assignment v of
  the observed vertices, read from the marginal on the observed vertices), `model_okb`
  (a model of the graph, `CORPUS.md` 5.2). Reading 77.
* `theories/VTree.v` (no source): `vtree` (a table of values indexed by value lists, one
  level per vertex), `vnil`, `vleaf`, `vkids`, `vget`, `vbuild`, `vupd`; theorems
  `vget_build`, `vget_upd`, and `vget_vnil`.
* `theories/FormulaList.v` (lemmas of finite combinatorics, no source): `all2_ltP`,
  `mem_assigns`, `assigns_uniq`, `size_assigns`, `mr_lt`, `nth_assigns_mr`,
  `nth_map_assigns`, `inr` (an environment in range), `upd_env_restr`, `upd_env_inr`,
  `restr_assigns`, `zeros_inr`, `agreel_ext`, `one_pass_fix` (one pass along a
  topological order solves every equation), `one_pass_lt`, `one_pass_ext`, `ins_sum`,
  `aggregate_sum`, `upd_env_notin`, `restr_upd_uniq`, `restr_upd_sub`, `upd_env_congr`,
  `agreel_restr`, `marg_wq` (a marginal read from its value tree is the sum of the
  weights that agree), `formula_eqbP`, `memo_ok`, `memo_find_ok` (a table found in the
  memo of subformulas has the property of every table in it).
* `theories/FormulaLink.v` (the link to R3): `iter_step_sol` (n rounds of the equations
  from any start give R3's `sol`, in an acyclic graph); `tolist`, `ofl`, theorem
  `sum_tolist` (a sum over R3's dependent assignments is a sum over value lists);
  `lawv`, `lawR`, `blaw`, `bgc`, `parsO`, `pmech`, `cpcm` (the corpus model as an R3
  `pcm` on R7's `cgraph n es L`: the latent vertices copy their background variable,
  which has their law; an observed vertex has a one-valued background variable and
  applies its table to its parents), `afin`, `ufin`; theorems `csol_sol` (the computed
  solution is R3's solution of M_x), `Pu_fin` (P(u) is R3's `Pu`), `agree_fin`, and the
  main theorem `px_def_Pdo`: for a well-formed model of an acyclic graph, the computed
  P_x(w) over R is R3's `Pdo cpcm X x W w`.

### Formulas

* Source: `CORPUS.md` 5.1 and 5.3; SP08 p. 1953 and SP06 p. 3 ("P(y | z, do(x)) =
  P_x(y, z) / P_x(z)"); SP08 p. 1952 (the expressions ID returns); Pearl09 eq. (25),
  p. 115. Readings 72, 73.
* Rocq: `theories/FormulaSem.v`: `feval` (the value of a formula at an environment, with a
  flag for a zero denominator; the direct definition), `fp_keys`, `free_vs` (the free
  vertices), `fvs`, `formula_eqb`, `memo_find`, `dflt`, `zenv`, and the shortcut: the
  table of every subformula over its free vertices, as a value tree, made from the tables
  of its parts, each distinct subformula once (`fp_tree`, `node2`, `mulr`, `divr`,
  `nodesum`, `dpt`; `fp_key` and the notation `memo` for the memo of subformulas),
  `py_tree` (the weights of M_x on Y for every x); `obs_set`, `disj`, `formula_wf`
  (`CORPUS.md` 5.1), `extra` (the free vertices outside X ∪ Y), `dsof`, `xys`, `env_of`
  (the environment (x, y, w)), the notation `result`, `result_at`, `results_with`,
  `model_eval` (the evaluation of a case in a model: positivity, and at every environment
  the values of X, Y and W, the formula's value, P_x(y), the zero-denominator flag, and
  whether the two values are equal).
* `theories/FormulaFast.v`: theorems `px_fast_def` (the shortcut P_x(w) is `px_def`, for
  W observed), `ptab_ofE` (the memo tables are `ptab`), `dpt_spec` (the table of a
  formula, `fspec`: at every environment in range it gives the value and the flag of
  `feval`), `model_positive_spec` (the positivity check is P(v) > 0, with P(v) =
  `px_def` with X empty, for every v), `px_fast_Pdo` (the shortcut P_x(w) is R3's
  `Pdo`), `model_eval_spec` (every result of `model_eval` over R is, at its environment
  s in range, `feval` of the formula at s, its flag, and R3's P_x(y) of `cpcm`); helpers
  `weight`, `weight_PuF`, `omask_nth`, `agree_mask`, `aggregate_wq`, `wq_ptab`,
  `cval_ext`, `csol_ext`, `ptab_ext`, `restr_lt`, `upd_restr_inr`, `upd_restr_agree`,
  `ptab_of_restr`, `fp_tree_spec`, `node2_spec`, `nodesum_spec`, `py_tree_px`,
  `result_at_val`, `result_at_flag`, `result_at_px`, and one equation per constructor
  (`feval_fP`, ..., `formula_wf_fSum`).

### The check of the formula cases

* Source: `CORPUS.md` 5.4 and 6, as amended for R8. Readings 72–76.
* Rocq: `theories/CorpusCheck.v`: `fc_id`, `fc_graph`, `fc_X`, `fc_Y`, `fc_formula`,
  `fc_models`, `fc_expected`, `formula_ok` (a well-formed formula case), `fc_evals` (every
  model evaluated over Q), `evals_zero`, `evals_pos`, `evals_agree`, `formula_answer`,
  `entry_of`, `formula_entry` (reasons 0, 1 and 2), `indexed`, `mk_detail`, `details_of`,
  `case_details`, `details_from`, `formula_details` (the details of the failing formula
  cases, entries of the notation `detail`); theorem `corpus_ok_formula` (in a passing
  corpus every formula case that is not a control is well-formed, meets no zero
  denominator, has positive models only, and its computed answer is its expected answer).
  `rocq/corpus/Run.v` prints the failure list, then `formula_details` with `Z_scope` open,
  before the theorem `corpus_agrees` (`corpus_ok ... = true`, by `vm_compute`), so that
  the details appear when it fails.
* `theories/CorpusSample.v` (R8 part): the back-door formula (Pearl09 eq. (25), p. 115)
  and the front-door formula (SP08 p. 1949; `CORPUS.md` section 7), each in two positive
  models of our own; the napkin formula on Pearl's napkin graph (W1 → W2 → X → Y, latent
  confounders of W1 and X and of W1 and Y), with W2 free, in a positive model of our own;
  the back-door formula without the factor P(z) (the negative control, formula case 3);
  P(y | x) on the back-door graph (expected false); P(y | do(x)) itself. Theorems by
  `vm_compute`: `sample_failures`, `sample_ok`, `sample_flipped_not_ok` (now with the
  formula control), `malformed_formula_failures` (ten malformed formula cases, among them
  a non-positive model), `zero_formula_failures` (the front-door formula in the model of
  `CORPUS.md` section 7, and the back-door formula in a non-positive model: reason 2),
  `sample_details`, `zero_formula_details` (the printed details). The data: in module
  `Sample`, with the names of the exported file, `corpus_version`, `corpus_counts`,
  `corpus_controls`, `dsep_chunk_0`, `dsep_cases`, `id_chunk_0`, `id_cases`, `bd_graph`,
  `bd_model1`, `bd_model2`, `bd_formula`, `fd_graph`, `fd_model1`, `fd_model2`,
  `fd_formula`, `np_graph`, `np_model`, `np_formula`, `formula_cases`; after it,
  `frontdoor_model`, `frontdoor_case`, `bd_model0`, `malformed_formula`, `zero_formula`.

## Readings taken

Each entry: the sentence (with paper and page), the readings it admits, the reading taken,
and why. In R1 some readings were marked "provisional", to be confirmed or revised by the
unit named; all of them are now settled, as the table below records. No reading is
provisional after R8.

### Status of the readings (R9)

The readings first taken as provisional (in R1), the unit that settled each, and the
page the settlement rests on. Only reading 21 changed in substance, and the change cites
the source's own text, not a corpus case; the first corpus run (R8) changed no reading.
After the owner's review V4, readings 8, 21 and 22 were revised once more (V4 response
2, the last column of the table): d-separation, d-connection, the back-door criterion
and the front-door criterion require their three sets to be pairwise disjoint, by the
owner's decision; reading 78 was added. V4 responses 4–6 changed no reading taken: they
justify reading 22 against Pearl09 p. 116 and SP08's wording, document line 5 in
reading 56, and give readings 1, 22, 23, 26, 33, 34 and 57 their alternatives and an
example where the choice matters (paragraphs "Alternatives" and "Where it matters").

| reading | settled in | outcome | page |
|---|---|---|---|
| "Hidden-variable DAG; latent vertices and SP08's U" (section R3 above) | R3 | fixed as stated there | RERS p. 344; SP08 p. 1943, p. 1944 |
| 2 (assumptions A, P(M), Q(M) of Def. 2) | R4 | confirmed (`Identifiable`) | Pearl09 p. 109; SP08 p. 1945 |
| 11 (independent backgrounds; a latent vertex may have any number of children) | R3 | confirmed | SP08 p. 1944, footnote 1; RERS Suppl. p. 3, Def. A.2 (ii) |
| 12 (latent vertices have no parents) | R3 | confirmed (`latent_exogenous`) | RERS p. 344; SP08 Def. 1, p. 1943 |
| 16 (eqs. (15), (17) on the hidden-variable DAG, factors as kernels) | R3 | confirmed (`factorization`, `truncated_factorization`) | SP08 pp. 1945–1946; SP06 p. 3 |
| 19 (the positive models of the bow) | R4 | confirmed (`bow_model`) | SP08 p. 1967 |
| 20 (back-door path; blocking a separate condition) | R5 | confirmed (`backdoor_path`) | Pearl09 p. 114; SP08 p. 1947 |
| 21 (back-door criterion for sets) | R5; V4 | revised in R5: pairwise disjointness of X, Y, S dropped from the definition, since Def. 3 states only its two conditions; revised after V4: added again, by the owner's decision | Pearl09 Def. 3, p. 114 |
| 22 (front-door criterion, condition (b)) | R5; V4 | confirmed (`frontdoor_criterion`); after V4, X, Y, Z pairwise disjoint added; V4 response 4: stated against Pearl09 p. 116 condition by condition, with examples where SP08's literal wording differs | SP08 p. 1949; Pearl09 p. 116 |
| 28 (the ID check as the control flow of lines 1–7) | R6 | confirmed (`id_step`, `ID`, `id_check`) | SP08 Fig. 4, p. 1952 |

Some readings treat a printed sentence as an apparent misprint (readings 1, 23, 33, 34),
or note that a sentence, read literally, does not fit the paper's own example (reading
22), or that a sentence does not fit a figure as transcribed (reading 57). These are
readings taken for this formalization, not claims about errors in the literature; none of
them has been checked against published errata.

1. **Pearl09 Def. 2, p. 109, eq. (10): "P(M_1) = P(M_1) ⇒ Q(M_1) = Q(M_2)".** The
   left-hand side, read literally, compares M_1 with itself, which would make the
   definition say that Q is constant on the class. Reading taken: an apparent misprint,
   read as P(M_1) = P(M_2) ⇒ Q(M_1) = Q(M_2) (as `Identifiable` states it, R4). Why: the
   next sentence ("equality of P's would entail equality of Q's") and SP08 Def. 2 ("all
   models in M which agree on θ will also agree on φ", p. 1945).

   *Alternatives (V4 response 6).* (i) The literal text: P(M_1) = P(M_1) ⇒ Q(M_1) =
   Q(M_2) for all M_1, M_2 that satisfy A; its premise always holds, so it asks
   Q(M_1) = Q(M_2) of any two such models. (ii) P(M_1) = P(M_2) ⇒ Q(M_1) = Q(M_2), the
   reading taken. (Reading 17 records a third form, "uniquely computable", for SP08
   Def. 2.)
   *Where it matters.* On every graph with an observed vertex. Under (i) a quantity is
   identifiable only if it is the same in all models on the graph. Then even the
   observed law is not identifiable (two positive models on the graph with one observed
   vertex and two different positive laws of its value differ in Q = P(v)), so the
   sanity theorem `observed_law_identifiable` would be false; so would
   `frontdoor_identifiable`, since P_x(y) depends on the mechanism of Y, which models on
   Fig. 2 (e) choose freely; and so would SP08's caption of Fig. 2, "Causal graphs
   admitting identifiable effect P(y|do(x))", already for Fig. 2 (a), X → Y, where
   P(y|do(x)) = P(y|x) varies with the model. `bow_not_identifiable` holds under both
   readings.

2. **Pearl09 Def. 2, p. 109: "A quantity Q(M) is identifiable, given a set of assumptions
   A".** P(M), Q(M) and A are not fixed by the text. Reading taken (confirmed in R4,
   `Identifiable`):
   * A: M is a model on the graph G (`pcm R G`), G is acyclic and its latent vertices
     have no parents (`acyclic G`, `latent_exogenous G`, reading 12), and the observed law
     of M is positive (`positive_law`, reading 18; the owner's decision, SP08 p. 1962).
     The conditions on G are premises of the definition: for a graph that violates them
     no model satisfies A, and eq. (10) holds vacuously. X and Y are sets of observed
     vertices (also premises, reading 14); they need not be disjoint (Pearl09 Def. 2 asks
     nothing of them; SP06 Def. 2 states disjointness for its conditional form).
   * P(M): the observed joint law of M, the function v ↦ P(v) on the assignments to the
     observed vertices (`observed_law`).
   * Q(M): the whole interventional law (x, y) ↦ P_x(y) = `Pdo M X x Y y`, for every x
     and y.
   * Value sets: the two models have the same observed value sets (otherwise P(M_1) and
     P(M_2) cannot be compared), and identifiability is required for every choice of them
     (finite, nonempty); the value sets of the background variables and of the latent
     vertices are arbitrary finite sets and may differ between the two models: they are
     among "the details of M_1 and M_2" that "do not matter" (Pearl09 p. 109). How the
     equality of the observed value sets is stated, and why the statement is faithful:
     reading 47.
   Why: SP08 p. 1945 ("T corresponds to a given graph"; "objects φ, θ are probability
   distributions derived from the PCM"); Pearl09 p. 109 ("the assumptions in A (e.g.,
   those encoded in the diagram)").

3. **SP08 p. 1947: "We will call the set {X ∈ G | De(X)_G = ∅} the root set of G."**
   With reflexive descendants (RERS p. 344: "every vertex is its own ancestor and
   descendant"; RERS Suppl. pp. 1–2: "or a = d") the root set would always be empty; with
   strict descendants it is the set of vertices without children. SP08 also needs
   reflexive ancestors: line 2 of ID removes V \ An(Y)_G, which would remove Y itself if
   An were strict, and Def. 4 needs reflexive De (reading 4). Reading taken: ancestors and
   descendants are reflexive (RERS's convention) everywhere; the root set is read as "the
   vertices without children". Why: it is the only reading under which Def. 4, line 2 of
   Fig. 4 and the root set all make sense.

4. **Pearl09 Def. 1, p. 106: "a collision node that is outside S and has no descendant in
   S"; SP08 Def. 4, p. 1945: "De(M)_G ∩ Z = ∅".** With strict descendants SP08's clause
   would let a collider in Z block the path. Reading taken: a collider M blocks iff no
   descendant of M, M itself included, is in the conditioning set. Pearl09's two
   conditions ("outside S" and "no descendant in S") say the same with either convention;
   RERS's m-connection ("every collider on the path is an ancestor of C", Suppl. p. 2) is
   its negation.

5. **Pearl09 p. 105: "A “path” is any consecutive sequence of edges"; SP08 p. 1945: "a
   sequence of distinct nodes"; RERS Suppl. p. 1: "distinct, adjacent edges [...] between
   distinct vertices".** Pearl09 allows repeated vertices. Reading taken (owner's
   decision): simple paths, with pairwise distinct vertices, at least one edge, between
   distinct endpoints. In a DAG without bidirected edges a path is determined by its
   vertex sequence, so paths are vertex sequences in which consecutive vertices are joined
   by an edge in either direction.

6. **Pearl09 Def. 1, p. 106: "p contains at least one arrow-emitting node that is in
   S".** An endpoint of p also "emits an arrow" when the first edge points away from it.
   Reading taken: only non-endpoint vertices count; an arrow-emitting node is a
   non-endpoint vertex that is not a collider on p (one of its two edges on p points away
   from it). Why: SP08 Def. 4 and SP06 Def. 1 list the patterns I → M → J, I ← M → J with
   M in the middle; RERS defines colliders and non-colliders as non-endpoint vertices
   (Suppl. p. 2); Pearl09's own examples use interior nodes.

7. **SP08 Def. 4, p. 1945: the patterns "I → M → J, I ↔ M → J, or I ← M → J".** They are
   written in one orientation. Reading taken: each pattern is read up to reversal of the
   path (I ← M ← J is the chain I → M → J read backwards). Why: d-separation of a path
   cannot depend on the direction in which the path is read; RERS Suppl. p. 2 lists both
   orientations. In R2 (DAGs) only the directed patterns occur.

8. **Pearl09 Def. 1: "If S blocks all paths from X to Y"; SP08 Def. 4: "Two sets X, Y are
   said to be d-separated given Z in G if all paths from X to Y in G are d-separated by
   Z".** For sets: which paths, and may the sets overlap? Reading taken: every path
   between a vertex of X and a vertex of Y is blocked (`blocks_all`); the path may pass
   through other vertices of X or Y (nothing excludes them). The definitions themselves
   do not state disjointness (Pearl09 Def. 1, p. 106; SP08 Def. 4, p. 1945; SP06 Def. 1,
   p. 3; RERS Suppl. pp. 2–3, m-separation of sets), but the sources use the set form
   for disjoint sets only: RERS p. 344, Proposition 1, "For disjoint subsets A, B, C ⊆ V
   (where C may be empty), A is d-separated from B given C in G if and only if A is
   m-separated from B given C in G(V)" (restated in the Supplement, p. 4); RERS p. 351,
   Def. 13, "for arbitrary disjoint sets A, B, C, (C may be empty)"; SP06 Def. 2, p. 3,
   "Y, X, Z are disjoint". Revised after V4 (the owner's decision): pairwise disjointness
   of X, Y, S is part of the set form, `dsep G X Y S` is `disjoint3 X Y S` together with
   `blocks_all G X Y S`, and the computable checks (`dsepb`, `dsepf`) test it. Until V4
   the definition was `blocks_all` alone, and the Rocq results and the corpus cases
   assumed the sets disjoint; on disjoint sets the two definitions agree, so no corpus
   answer changed (the corpus requires disjoint sets, `CORPUS.md` section 3, reading 64).
   `dsep_vertices` (two vertices) is unchanged. For d-connection, see reading 78.

9. **SP08 Def. 1, p. 1943: "and such that ⋃F is a function from U to V".** Read as: the
   equations have exactly one solution for every u. Reading taken: this is guaranteed by
   acyclicity (SP08 p. 1944, "all induced graphs must be acyclic"), and the solution is
   computed along the graph's topological order; the Rocq model does not carry it as a
   separate hypothesis. Value sets are finite (owner's decision; SP08 does not say).

10. **SP08 p. 1944: "Any two variables V_i ∈ U ∪ V, V_j ∈ V such that V_i appears in the
    description of f_j are connected by a directed arrow from V_i to V_j."** "Appears in
    the description" can mean that f_j really depends on V_i (the graph is determined by
    the functions), or that f_j may depend on V_i. Reading taken: a model is on the graph
    G when each f_j depends only on the parents of V_j in G (and its own private
    background variable); it need not depend on all of them. Why: SP06 p. 3 ("if f_Y
    possibly uses the values of X"), Pearl09 p. 105 ("An arrow merely indicates the
    possibility of causal connection"), and SP08's own counterexamples use functions that
    ignore a parent (Theorem 10's M², "Y is set to 0", p. 1967).

11. **SP08 p. 1944: "P(u) = ∏_{u_i∈u} P(u_i), and each U_i ∈ U is used in at most two
    functions in F."** Reading taken (confirmed in R3): background variables are mutually
    independent; a shared one (a latent vertex) may have any number of children. Why:
    footnote 1 (p. 1944) says the results generalize; RERS works with arbitrary
    hidden-variable DAGs and shows that only the latent projection matters (p. 365,
    Corollary 49); a latent vertex with k children projects to the arcs between each pair
    of them (RERS Suppl. p. 3, Def. A.2 (ii)).

12. **RERS p. 344: "Given a DAG G with vertex set V ∪̇ L where L is the set of latent
    variables".** Latent vertices may have parents in RERS; SP08's U are exogenous.
    Reading taken (confirmed in R3, as the predicate `latent_exogenous`): latent vertices
    have no parents, so that they are
    exactly SP08's shared U, and the latent projection is simply: the directed edges
    between observed vertices, and an arc between two observed vertices with a common
    latent parent. Observed vertices have private background variables that are not
    vertices (see "Hidden-variable DAG" above). Why: it keeps SP08 Def. 1 as the model, as
    the owner decided, and every ADMG is the projection of such a graph (one latent vertex
    per arc).

13. **SP08 p. 1944: "P(γ) = ∑_{u | u ⊨ γ} P(u)".** For finite value sets the sum is a
    finite sum over background assignments. Reading taken: P_x(w) is the sum of P(u) over
    the background assignments u at which the solution of M_x takes the values w on W;
    P(u) is the product of the laws of the background variables (latent and private).

14. **SP06 p. 3: "a new function that outputs a constant value x given by do(x)"; SP08
    p. 1947: "set them independently to constant values x".** Reading taken: M_x replaces
    the function of every vertex in X by the constant from x and leaves everything else
    unchanged; X is a set of observed vertices.

15. **SP08 p. 1953: P(y|do(x), z) "defined to be equal to P(y, z|do(x))/P(z|do(x))".**
    Undefined when P(z|do(x)) = 0. Reading taken (R3): the quotient in the number field,
    with q / 0 = 0 (MathComp's convention); the results use it only where the denominator
    is positive. Why: SP06 p. 3 ("we must make sure that P_x(z) > 0").

16. **Pearl09 Theorem 1 and Corollary 1, pp. 110–111: "Any distribution generated by a
    Markovian model", "P(v_i|pa_i) are the pre-intervention conditional probabilities".**
    Pearl09 states (15) and (17) for Markovian models (one independent error term per
    variable) and with conditional probabilities, undefined when P(pa_i) = 0. Reading
    taken (confirmed in R3): (15) and (17) are stated for the hidden-variable DAG with its
    latent vertices (SP08 p. 1946, "P(v, u) = ∏_i P(x_i|pa(x_i)_G)"; SP06 p. 3, "Pa* also
    includes unobservable parents"), with the private background variables summed out;
    the factor of v_i is the mechanism's kernel, the probability that f_i, fed with the
    parent values pa_i and its private background variable, outputs v_i. It equals the
    conditional probability P(v_i|pa_i) whenever P(pa_i) > 0. "|_{x=x_0}" in (17) means
    that parent values in X are taken from x_0, and the product is a law on V \ X (with
    the latent vertices summed out for the observed law).

17. **SP08 Def. 2, p. 1945: "We say that φ is θ-identified in T if φ is uniquely
    computable from θ in any M ∈ M."** "Computable" could require an algorithm. Reading
    taken: the agreement form the same definition gives ("all models in M which agree on θ
    will also agree on φ"), with no computability requirement.

18. **Positivity.** Pearl09 Def. 2 and SP08 Def. 2 do not mention it; SP06 pp. 2–3
    explicitly does not assume it; SP08 p. 1962 says "we can assume P(v) is positive", and
    its counterexamples are made positive (p. 1967). Reading taken (owner's decision):
    "identifiable" quantifies over models on the graph whose observed law is positive
    (P(v) > 0 for every assignment v to the observed vertices). P_x(y) itself is defined by
    SP08's sum (reading 13) and needs no positivity. Confirmed in R4 (`positive_law`);
    `Identifiable` asks it of both models (with equal observed laws, either implies the
    other).

19. **SP08 p. 1967: "it is straightforward to modify the proof for the positive case by
    letting f_Y functions in both models return 1 half the time, and the values outlined
    above half the time."** "Half the time" needs a source of randomness. Reading taken
    (confirmed in R4, `bow_model`): Y gets a private fair coin c, and f_Y returns 1 when
    c = 1 and the value of the unmodified model when c = 0: Y = c ∨ (U ⊕ X) in M¹ and
    Y = c in M². The proof text says "all 3 variables are boolean": the three are U, X and
    Y. In the Rocq models every background variable is a fair coin; U is the coin of the
    latent vertex, and f_X ignores the coin of X. Then X = U and Y = c in both models, so
    P(X, Y) = 1/4 for each of the four pairs (positive, and the same in both models),
    while under do(X = x) the event Y = 0 is "c = 0 and U = x" in M¹ (probability 1/4)
    and "c = 0" in M² (probability 1/2): the effects differ, as in SP08's non-positive
    models (0.5 against 1). Rocq proves the strict inequality (`bow_effects_differ`),
    which is what the argument needs.

20. **Pearl09 Def. 3, p. 114: "all paths that end with an arrow pointing to X"; SP08
    p. 1947: "A path connecting X and Y which begins with an arrow pointing to X"; SP06
    p. 3: "A d-connected path starting from a node X with an arrow pointing to X".** The
    three say the same about the edge at X: it has its arrowhead at X. SP06 also requires
    the path to be d-connected. Reading taken (confirmed in R5, `backdoor_path`): a
    back-door path from x to y is a path (R2's simple path) from x to y whose edge at x
    points into x, including an edge from a latent parent; blocking is a separate
    condition (`backdoor_blocked`). The path may pass through latent vertices, which are
    never in an adjustment set (reading 21), so a fork at a latent vertex is never
    blocked (`fdG_no_backdoor`). For sets, "back-door paths from X to Y" are the
    back-door paths from a vertex of X to a vertex of Y (as reading 8 for d-separation).
    Why: Pearl09 Def. 3 asks the set S to block the back-door paths, which presupposes
    that they may be unblocked; SP08's front-door criterion says "all back-door paths
    from Z to Y are blocked by X", in the same sense.

21. **Pearl09 Def. 3, p. 114: "No element of S is a descendant of X".** Pearl09 states the
    criterion for single variables X, Y; SP08 pp. 1948–1949 uses sets. Reading taken
    (revised in R5 and again after V4, `backdoor_criterion`): the criterion is a property
    of sets X, Y, S of vertices with four conditions: X, Y, S are pairwise disjoint
    (`disjoint3 X Y S`, as for d-separation, reading 8); S is a set of observed vertices
    (Pearl09 p. 116: "no set of observed covariates can block the paths"; p. 115: the
    factors of eq. (25) "are estimable [...] from the pre-interventional data"); no
    element of S is a descendant (reflexive, reading 3) of an element of X,
    `S :&: de_set G X == set0`, which also makes S and X disjoint; S blocks every
    back-door path from a vertex of X to a vertex of Y. History: the provisional reading
    (R1) asked X, Y, S to be pairwise disjoint; R5 dropped that from the definition,
    since Def. 3 does not ask it; after V4 the owner decided to add Pearl's disjointness
    conditions again. No page of the sources states them for the criterion: Pearl09
    Def. 3 and its surrounding text (pp. 113–115, eq. (25)) do not use the word
    "disjoint" (the only occurrence in Pearl09 is at eq. (41), p. 131, an unrelated
    statement), and SP08 pp. 1948–1949 and SP06 p. 3 state none either. The condition is
    therefore recorded as the owner's decision, in the form the sources use for
    d-separation of sets (reading 8). In the back-door graph X, Y, Z are distinct
    (`bdG_backdoor`). Formula (25) is stated under positivity (reading 51), so that
    P(Y = y | X = x, S = s) is defined.

22. **SP08 p. 1949: "Clearly, in order for this to happen Z must d-separate all
    front-door paths from X to Y."** Two readings: (a) every path from X to Y whose first
    edge points away from X is blocked by Z; (b) every directed path from X to Y contains
    a vertex of Z (the form of Pearl09's derivation on p. 116, below). (a) implies
    (b): a directed path from X to Y that avoids Z is a front-door path that Z does not
    block. "there are no back-door paths from X to Z": read literally, it does not hold in
    the paper's own example, Fig. 2 (e), which has the back-door path X ↔ Y ← Z (blocked
    at the collider Y); read as "no back-door path from X to Z is d-connected given the
    empty set" (SP06 p. 3 defines back-door paths as d-connected; Pearl09 p. 116: "there
    exists no unblocked back-door path from X to W_3"). "all back-door paths from Z to Y
    are blocked by X": as written. Reading taken (confirmed in R5): condition (b), with
    the other two conditions as just read, is the definition `frontdoor_criterion`
    (condition (b) is `intercepts`). After V4 (the owner's decision) the definition also
    requires X, Y and Z to be pairwise disjoint (`disjoint3 X Y Z`): Z disjoint from X
    and Y follows SP08 p. 1949, "a set Z located downstream of X but upstream of Y", and
    "the front-door criterion fails since no intermediate variables between X and Y exist
    in the graph" (Z consists of intermediate variables, neither X nor Y); X disjoint
    from Y is not stated on p. 1949; it is the condition of the effect P(y|do(x)) that
    the criterion identifies (reading 31; SP06 Def. 2, p. 3, "Y, X, Z are disjoint"), and
    it is recorded as the owner's decision. Why (b): it is the weaker of the two, so the
    formula proved under it also covers (a), and it is what SP08's justification
    describes ("the downward flow of the effect of X on Y can be decomposed into the flow
    from X to Z, and the flow from Z to Y"). Reading (a) is defined as well
    (`frontdoor_blocked`), and the graph of Fig. 2 (e) satisfies both (`fdG_frontdoor`,
    `fdG_frontdoor_paths`), so the choice does not affect R5's results.

    *Pearl09's form, condition by condition (V4 response 4).* Pearl09 has no definition
    of the front-door criterion: the word "front-door" does not occur in it, and its one
    front-door passage is in Section 3.3.2, "General control of confounding" (p. 116), on
    the model of its Fig. 4 (p. 114) "if W_3 is the only observed covariate": "first we
    estimate P(w_3|do(x)) = P(w_3|x) (by virtue of the fact that there exists no
    unblocked back-door path from X to W_3), second we estimate P(y|do(w_3)) (since X
    constitutes a sufficient set for the effect of W_3 on Y) and, finally, we combine the
    two effects together and obtain P(y|do(x)) = ∑_{w_3} P(w_3|do(x))P(y|do(w_3)) (26)".
    SP08 names the criterion "the front-door criterion (Pearl, 1995, 2000)" (p. 1949);
    those two publications are not in the source pack, and nothing here rests on them.
    The five conjuncts of `frontdoor_criterion G X Y Z`, with X = {X}, Y = {Y} and
    Z = {W_3}, against p. 116:
    * `disjoint3 X Y Z`: W_3 is a covariate other than X and Y; X ≠ Y is the owner's
      decision (above).
    * `Z \subset observed G`: W_3 is "the only observed covariate" (p. 116: "no set of
      observed covariates can block the paths from X to Y through Z_3").
    * `intercepts G X Y Z`: eq. (26) sums over w_3 alone, which carries the whole effect
      of X on Y only if every directed path from X to Y passes through W_3; in Fig. 4 the
      only one is X → W_3 → Y (`SOURCES.md` R5.4). Pearl09 does not state this as a
      condition; SP08 states it as "the flow from X to Z, and the flow from Z to Y".
    * `backdoor_blocked G X Z set0`: "there exists no unblocked back-door path from X to
      W_3", blocked as in Def. 1 by the empty set.
    * `backdoor_blocked G Z Y X`: "X constitutes a sufficient set for the effect of W_3
      on Y", i.e. {X} is admissible by Def. 3 (p. 114) relative to (W_3, Y). Its
      condition 2 is this conjunct. Its condition 1 (no element of X is a descendant of
      an element of Z) follows from the previous conjunct and disjointness: a directed
      path z → ··· → x, cut at its last vertex in Z and the first vertex of X after it,
      read from x, is a back-door path from X to Z without colliders, which the empty set
      does not block. (R5's `backdoor_criterion G Z Y X` also asks X observed;
      `frontdoor_criterion` does not, and R4's `Identifiable` takes X observed, reading 2.)
    On Fig. 4 with W_3 the only observed covariate, {W_3} satisfies all five (argued, not
    checked in Rocq: R5's enumerating checks are too slow for 8 vertices): X's only child
    is W_3; W_3's other neighbour Y has no child, so a path from X that reaches W_3
    through Y has the collider Y; W_3's only parent is X, which is a non-collider on
    every back-door path from W_3.

    *SP08's wording (p. 1949) against the definition.* (1) "Z must d-separate all
    front-door paths from X to Y": the literal reading is (a), `frontdoor_blocked`; the
    definition takes (b), `intercepts`, the form of Pearl09 above; (a) implies (b).
    (2) "there are no back-door paths from X to Z": literally, no such path at all; the
    definition takes "none is unblocked given the empty set", Pearl09's "no unblocked
    back-door path". (3) "all back-door paths from Z to Y are blocked by X": the two
    coincide (`backdoor_blocked G Z Y X`). Where the wordings give different answers
    (`theories/FrontDoorReadings.v`):
    * Condition (2) on SP08's own Fig. 2 (e) (`fdG`): X ← U → Y ← Z is a back-door path
      from X to Z (`fdG_literal_backdoor`), so the literal wording says that the
      criterion fails there, where SP08 says "The front-door criterion holds in the graph
      shown in Fig. 2 (e)"; as taken it holds (`fdG_frontdoor`): the collider Y blocks
      the path.
    * Condition (1) for a set X: the graph `fd2G` of our own, Fig. 2 (e) with a second
      treatment (U latent; U → X_1, U → Y, X_1 → Z, X_2 → Z, Z → Y), X = {X_1, X_2},
      Y = {Y}, Z = {Z}. Reading (b): the criterion holds (`fd2_frontdoor`). Reading (a):
      it fails, since {Z} does not block the front-door path X_2 → Z ← X_1 ← U → Y, whose
      collider Z is in Z and whose non-colliders X_1, U are not
      (`fd2_not_frontdoor_paths`). ID identifies P(y | do(x_1, x_2)) there (`fd2_id`).
      The literal condition (2) fails there as well (X_1 ← U → Y ← Z).
    * Condition (1) for a single vertex X = {x}, in an acyclic graph: once (2) and (3)
      hold as taken, (b) implies (a), so the two readings give the same criterion (an
      argument, not a Rocq theorem). Let p be a front-door path from x to y ∈ Y that Z
      does not block. By (b) p is not directed (a directed one has an interior
      non-collider in Z), so it has colliders C_1, ..., C_k, in order from x, each an
      ancestor of a vertex of Z, and p runs x → ··· → C_1. x is a descendant of C_k:
      otherwise a directed path from C_k to some z ∈ Z, read backwards and continued
      along p from C_k to y, cut at its first vertex on p, is a back-door path from z to
      y with no collider and without x, against (3). If x is a descendant of C_j
      (j ≥ 2), it is one of C_{j−1}: p has a vertex f between them with directed paths
      f → ··· → C_j → ··· → x and f → ··· → C_{j−1} → ··· → z (z ∈ Z); joined at their
      last common vertex they give a back-door path from x to z with no collider, against
      (2), unless that vertex is x, i.e. x is below C_{j−1}. So x is a descendant of
      C_1, and C_1 of x: a directed cycle.

    *Alternatives (V4 response 6).* For SP08's three conditions (p. 1949): (1) (a) the
    literal "Z blocks every front-door path from X to Y", or (b) "every directed path
    from X to Y meets Z" (taken); (2) the literal "no back-door path from X to Z at all",
    or "none is unblocked given the empty set" (taken; with SP06's definition of a
    back-door path as d-connected, p. 3, the literal wording says the same); (3) only the
    reading as written.
    *Where it matters.* (2): on SP08's own Fig. 2 (e) (`fdG_literal_backdoor`, above).
    (1): on `fd2G`, for the set X = {X_1, X_2} (`fd2_frontdoor`,
    `fd2_not_frontdoor_paths`, `fd2_id`, above). For a single treatment vertex the two
    readings of (1) cannot give different criteria once (2) and (3) hold as taken (the
    argument above), so the choice matters only for sets X.

23. **SP08 p. 1949: "the first term is identifiable by the back-door criterion and equal
    to ∑_z P(y|z, x)P(x)".** The summation index is read as an apparent misprint: the
    back-door adjustment for the effect of Z on Y with the adjustment set X sums over the
    values of X (Pearl09 eq. (25) with S = X). Reading taken (confirmed in R5,
    `frontdoor_formula`): P(y|do(z)) = ∑_{x′} P(y|z, x′)P(x′), so the front-door formula
    is P(y|do(x)) = ∑_z P(z|x) ∑_{x′} P(y|z, x′)P(x′). Read with ∑_z, the term would sum
    over the values of Z, which the term P(y|do(z)) fixes.

    *Alternatives (V4 response 6).* (i) The literal ∑_z P(y|z, x)P(x), with x the value
    set by the outer do(x): a sum over the values of Z, whose bound z hides the z of
    P(y|do(z)); (ii) the summation index read as a misprint for a fresh value x′ of X,
    ∑_{x′} P(y|z, x′)P(x′), Pearl09 eq. (25) with S = {X} (taken).
    *Where it matters.* In every positive model on Fig. 2 (e). Under (i) the term does
    not depend on the z of P(y|do(z)), and its sum over the values y of Y is
    |val(Z)| · P(X = x), not 1 in general: with Z binary and P(X = x) = 1/4 it is 1/2, so
    (i) is not even a law of Y. Under (ii) it is the back-door formula, a law of Y for
    each z. `frontdoor_formula` is proved with (ii), and the sample corpus's front-door
    formula case (`fd_formula`, `CorpusSample.v`, ∑_z P(z|x) ∑_{x′} P(y|z, x′)P(x′)) is
    checked against P_x(y) in two positive models (`sample_ok`).

24. **SP08 p. 1947: "G_{X̄,Y̲} stands for a directed graph obtained from G by removing all
    incoming arrows to X".** In a semi-Markovian graph, is a bidirected arc at X an
    "incoming arrow"? Reading taken: in the hidden-variable DAG, G_{X̄} removes every edge
    into a vertex of X, including the edges from latent parents, so the arcs at X disappear
    from the projection. Why: SP08 p. 1947 ("M_x induces G_{X̄}": in M_x the vertices of X
    no longer use any background variable). ID uses G_{X̄} only through An(Y)_{G_{X̄}}
    (line 3), where only directed edges matter, so both readings give the same algorithm.

25. **SP08 Defs. 8–9, p. 1947: confounded path; "A graph G where any pair of observable
    nodes is connected by a confounded path is called a c-component".** Reading taken: in
    the mixed graph, a confounded path is a path of bidirected arcs (in the hidden-variable
    DAG, a path V ← U → V ← U → ... → V whose arrowheads all point at observed vertices);
    a set S of vertices is a c-component of G when every two of its vertices are joined by
    such a path inside G_S (RERS Def. 3, p. 346: "with every vertex on the path in C"); a
    single vertex is a c-component; C(G) is the partition of the vertices of G into maximal
    c-components (SP06 p. 3: "uniquely partitioned"). "S ∈ C(G)" and "S ⊂ S′ ∈ C(G)" in
    Fig. 4 compare vertex sets.

26. **SP08 Fig. 4, line 4: "if C(G \ X) = {S_1, ..., S_k}" followed by "if C(G \ X) =
    {S}".** Read literally, line 4 also matches k = 1. Reading taken: line 4 applies when
    k ≥ 2; lines 5–7 when k = 1. Why: the indentation and the second "if" introduce the
    case k = 1; with k = 1, line 4 would call ID(v \ x, x, P, G), which reaches line 4
    again with the same graph and sets, and never terminates.

    *Alternatives (V4 response 6).* (i) The literal one: line 4 applies for every
    k ≥ 1, before lines 5–7; (ii) line 4 for k ≥ 2, lines 5–7 for k = 1 (taken); (iii)
    for k = 1 both line 4 and lines 5–7 apply, and either may be chosen.
    *Where it matters.* On every graph where ID should fail, first on the bow, Fig. 1 (a),
    at the first step: C(G \ {X}) = {{Y}}, so k = 1 (`bow_k1`, `theories/IdReadings.v`).
    Under (ii) line 5 fails at once (the trace is the single line 5), which is SP08's
    answer (Theorem 10, p. 1949; `bow_not_identifiable`). Under (i) line 4 makes the
    single call ID(y, v \ {y}, P, G) on (V, V \ {Y}, {Y}) = ({X, Y}, {X}, {Y}), the input
    itself (`bow_k1`), so the recursion never ends. In general, under (i) lines 5–7 are
    never reached on input with Y nonempty and disjoint from X (V \ X ⊇ Y is nonempty,
    so k ≥ 1), and ID can never throw FAIL. Under (iii) the answer on the bow depends on
    the choice.

27. **Page of the hidden-variable DAG.** The brief cites RERS p. 343. In the arXiv v6 PDF
    the sentence "Given a DAG G with vertex set V ∪̇ L where L is the set of latent
    variables" is on printed page 344 (Section 2.1); printed page 343 is the end of the
    introduction. The arXiv printed numbers run from 334 to 371, beyond the journal's
    334–361, so they belong to the arXiv layout, not the journal's; `SOURCES.md` cites the
    arXiv printed numbers.

28. **SP08 Fig. 4, INPUT: "x,y value assignments, P a probability distribution, G a
    causal diagram."** ID manipulates expressions; the question of R6 is whether it
    returns or fails. Reading taken (confirmed in R6): the ID check is the control flow of
    lines 1–7 on (G, X, Y): it is true when every recursive call ends in line 1 or line 6,
    and false when one reaches line 5 (FAIL). The tests of lines 1–7 depend only on G, X
    and Y, never on P, so P is dropped. G is the mixed graph (latent projection) of the
    hidden-variable DAG; G_{An(Y)} and G_{S′} are induced subgraphs of it. In R6
    (`id_step`, `ID`, `id_check`) ID returns `Some true` or `Some false` (FAIL).

29. **SP08 Fig. 4, line 5: "throw FAIL(G, G ∩ S)"; SP06 Fig. 2, line 5: "throw FAIL(G,
    S)".** The two printings differ in the second component of the hedge. Reading taken:
    only the failure itself is formalized (FAIL ↦ false); the hedge is not returned.

30. **SP08 Fig. 4, line 7: "if (∃S′) S ⊂ S′ ∈ C(G) return ID(y, x ∩ S′, ..., G_{S′})".**
    Reading taken: ⊂ is proper inclusion; S′ is the maximal c-component of G that contains
    S (unique, since C(G) partitions the vertices); the call works on the induced subgraph
    G_{S′} with the intervention set X ∩ S′. Lines 5–7 are exhaustive: S is contained in a
    unique S′ ∈ C(G), and either S′ = ver(G) (line 5), or S = S′ (line 6), or S ⊂ S′
    properly (line 7).

31. **SP08 Fig. 4, line 1: "if x = ∅".** x is a value assignment; read as "X is empty".
    The algorithm's input sets are not stated. Reading taken: X and Y are disjoint sets of
    observed vertices and Y is nonempty (the corpus requires it); for Y empty, P_x(∅) = 1
    and there is nothing to identify.

32. **Topological order π, SP08 Fig. 4, lines 6–7: "some topological ordering π in G".**
    Reading taken: any topological order of the current graph; the check does not depend
    on it (it appears only in the returned expression).

33. **SP08 pp. 1952–1953, ID on Fig. 3 (a): "Since G = G_{An({Y_1,Y_2})},
    C(G \ {X}) = {G}, and W = {W_1}, we invoke line 3".** C(G \ {X}) cannot contain G,
    which contains X. Reading taken: the equation is read as a misprint for
    C(G \ {X}) = {G \ {X}}, which holds (W_1, W_2, Y_1, Y_2 are joined by arcs); the
    algorithm reaches line 3 before line 4 in any case.

    *Alternatives (V4 response 6).* (i) The literal C(G \ {X}) = {G}, false of every
    graph that contains X (every c-component of G \ {X} lacks X); (ii)
    C(G \ {X}) = {G \ {X}} (taken); (iii) C(G) = {G}.
    *Where it matters.* Nowhere: on Fig. 3 (a), (ii) and (iii) both hold (`fig3a_C`,
    `theories/IdReadings.v`: C(G \ {X}) is the single set {W_1, Y_1, W_2, Y_2}, C(G) the
    single set of all five vertices), and the sentence is a remark of the walk-through
    that no step of ID reads: the step it introduces is line 3, taken because
    W = {W_1} ≠ ∅ (`fig3a_line3`), before lines 4 and 5 compute C(G \ X) or C(G). The
    answer and the trace (`fig3a_id`, `fig3a_lines`) are the same under every reading.

34. **SP08 p. 1953: "Putting everything together, we obtain:
    P_x(y_1, y_2) = ∑_{w_2} P(y_1, w_2) ∑_{w_1} P(y_1|x, w_1)P(w_1)."** Two sentences
    earlier the second factor is derived as P_{w,x,y_1}(w_2, y_2) = P(w_2, y_2). Reading
    taken: the formula is read as a misprint for
    ∑_{w_2} P(w_2, y_2) ∑_{w_1} P(y_1|x, w_1)P(w_1), which is the expected formula of the
    corresponding corpus case.

    *Alternatives (V4 response 6).* (i) The literal
    ∑_{w_2} P(y_1, w_2) ∑_{w_1} P(y_1|x, w_1)P(w_1), with y_1 twice and y_2 absent;
    (ii) ∑_{w_2} P(w_2, y_2) ∑_{w_1} P(y_1|x, w_1)P(w_1) (taken), the line-4 expression
    ∑_{w_2} P_{x,w_1,w_2,y_2}(y_1)P_{w,x,y_1}(w_2, y_2) with the two factors the text
    derives, P_{w,x,y_1}(w_2, y_2) = P(w_2, y_2) and
    P_{x,w_1,w_2,y_2}(y_1) = P_w(y_1) = ∑_{w_1} P(y_1|x, w_1)P(w_1).
    *Where it matters.* In every model on Fig. 3 (a) where P(Y_2 = y_2) ≠ P(Y_1 = y_1)
    for some values with ∑_{w_1} P(y_1|x, w_1)P(w_1) ≠ 0: with A(y_1) for that sum,
    (i) is P(y_1) A(y_1) and (ii) is P(y_2) A(y_1). In particular (i) does not depend on
    y_2, while (ii) does, through P(y_2).

35. **SP08 Def. 16, p. 1950: "and R ∈ An(Y)_{G_{X̄}}".** R is a set (the root set).
    Reading taken: R ⊆ An(Y)_{G_{X̄}}, as in SP06 Def. 5, p. 4 ("R ⊂ An(Y)_{G_x̄}"). Hedges
    are not formalized in R2–R6; the reading is recorded for later units.

36. **RERS p. 344: "a DAG G with vertex set V ∪̇ L"; R2's graph.** Reading taken: a graph
    is an edge relation on 'I_n with a set of latent vertices; R2 puts no condition on
    the latent set (reading 12's "latent vertices have no parents" is R3's condition on a
    model's graph). Paths, ancestors and d-separation run over all vertices, latent ones
    included, as in the hidden-variable DAG; the conditioning sets are any sets of
    vertices. Acyclicity is not part of the graph: the theorems that need it assume it.
    Why: d-separation in the hidden-variable DAG is Pearl's d-separation in a DAG over
    V ∪ L (RERS Suppl. p. 3, "if G is a DAG then the above definition is identical to
    Pearl's d-separation criterion").

37. **Pearl09 p. 105: "A “path” is any consecutive sequence of edges"; RERS Suppl. p. 1:
    "it is necessary to specify a path as a sequence of edges rather than vertices".**
    Without acyclicity both u → v and v → u may be edges, and a vertex sequence does not
    say which edge a path uses. Reading taken: a path records the direction of each of
    its edges (a step (d, v)); in an acyclic graph the direction is determined by the two
    vertices (`step_dir`), so this agrees with reading 5.

38. **The sanity examples (chain, fork, collider).** "d-separated given {b}" holds for a
    graph that is the chain, not for every graph that contains a chain. Reading taken:
    the d-connection statements are proved for every graph that contains the pattern
    (with a, b, c distinct and the condition on S); the d-separation statements for every
    acyclic graph in which a's only neighbour is b and b's only neighbours are a and c (c
    may have other neighbours). The concrete graphs on 'I_3 and 'I_4 are checked by the
    computable check. Since V4 (reading 8) the sets must be pairwise disjoint, so every
    statement assumes a, b, c distinct, and the d-connection statements given S also
    assume a and c outside S (the child d of `collider_dconnected_given_child` differs
    from a and c); `adjacent_dconnected` assumes `disjoint3 X Y S`.

39. **The computable check.** MathComp's enumeration of 'I_n (`ord_enum`, through `insub`
    and the opaque `idP`) and its finite sets do not reduce under `vm_compute`. Reading
    taken (an implementation choice, not a reading of a source): the check lists the
    vertices itself (`verts`) and takes the sets X, Y, S as sequences; `dsepP` states that
    it decides `dsep` on the finite sets `[set x in xs]`, ..., for every graph.

40. **SP08 Def. 1, p. 1943: "U is a set of background or exogenous variables"; "each f_i is
    a mapping from a subset of U ∪ V \ {V_i} to V_i".** SP08 does not say what value sets
    the variables have, nor which background variables each f_i reads. Reading taken:
    every vertex v, latent or observed, has a finite, nonempty value set and a private
    background variable u_v with a finite law of its own, the backgrounds being mutually
    independent; f_v reads the values of the parents of v and u_v. A latent vertex without
    parents then takes the value f_l(u_l), which is a background variable with the image
    law, and every finite law on its value set arises (u_l with that law and f_l the
    identity); so SP08's U is the set of the latent vertices together with the private
    backgrounds of the observed ones. Nonempty: with an empty value set the equations
    have no solution and there is no P(v); reading 2 already asks for nonempty value
    sets. Why: one kind of vertex makes the solution, the kernels and eq. (15) uniform
    over V ∪ L, as in SP06 p. 3 ("Pa*(.)_G also includes unobservable parents").

41. **Pearl09 and SP08 write P(y), P(y, z), P_x(y) for value assignments y, z, x to sets
    of variables.** Reading taken (a representation, not a change of meaning): a value
    assignment to a set W is represented by an assignment of all vertices of which only
    the values on W are read (`prob_agree`); y and z in P(y, z) and P(y | z) are read off
    one assignment. A sum over the values of a set D of vertices is a sum over the
    assignments that agree with a fixed assignment outside D; `prob_marginal_sub` states
    "a marginal of a marginal is the smaller marginal" in this form.

42. **SP08 Def. 1, p. 1943: "⋃F is a function from U to V".** Reading taken: the function
    from U to V is computed: `sol M u` applies the equations n times, starting from an
    arbitrary assignment; in an acyclic graph the result solves the equations (`sol_eq`)
    and is their only solution (`sol_unique`), so it does not depend on the starting
    assignment. P(γ) is defined from `sol` (reading 13). For a graph with a directed cycle
    `sol` is still defined but need not be a solution; every theorem that needs it
    assumes `acyclic G` (reading 9).

43. **Pearl09 Theorem 1, eq. (15): "P(v_i|pa_i)".** As a conditional probability it is
    undefined where P(pa_i) = 0. Reading taken: the factor is the kernel of the mechanism,
    the probability that f_i(pa_i, u_i) = v_i under the law of u_i, defined for every
    pa_i; `prob_parents_kernel` proves P(v_i, pa_i) = kernel · P(pa_i) for every
    assignment, hence `kernel_cond`: kernel = P(v_i | pa_i) wherever P(pa_i) ≠ 0. Pa_i
    includes the latent parents (reading 16).

44. **SP08 p. 1947: "M_x induces G_{X̄}".** Reading taken: the submodel M_x is a model on
    the same graph G (its functions for the vertices of X read no parent at all, which a
    model on G may do, reading 10); the definition accepts any set X of vertices, and the
    values of x outside X are not read. Reading 14 (X a set of observed vertices) is a
    condition of the results that need it, from R4 on.

45. **Pearl09 Corollary 1, eq. (17): "P(v_1, ..., v_k|do(x_0)) = ∏_{i|V_i∉X} P(v_i|pa_i)
    |_{x=x_0}".** Reading taken: the joint law of all vertices of M_x at an assignment a
    is the product of the kernels of M of the vertices outside X, at a, if a agrees with
    x on X, and 0 otherwise; the parent values in X are then those of x ("|_{x=x_0}").
    The law on V \ X of the corollary is this joint law at the assignments that agree
    with x on X (`truncated_factorization_agree`).

46. **Pearl09 eq. (7), p. 108: "P_M(y|do(x)) ≜ P_{M_x}(y)".** Reading taken: `Pdo M X x Y
    y` is the probability, in the submodel M_x, of the event Y = y, with x and y given by
    two assignments of which only the values on X and on Y are read. It is a definition,
    as in Pearl09.

47. **Pearl09 Def. 2, p. 109: "P(M_1) = P(M_2)", for two models whose value sets are
    fields of the model (R3, reading 40).** The observed laws of two models are functions
    on two types of assignments, which are equal only as a proposition. Reading taken (a
    representation): `same_observed_values M1 M2` is a family E of equalities of finite
    types `value M1 v = value M2 v`, one for each observed vertex v; `vcast` carries a
    value of M1 at v to M2 along E; `corresp E a1 a2` says that the assignments a1 of M1
    and a2 of M2 give corresponding values to every observed vertex (the latent values are
    not compared). "Same observed law" is: `observed_law M1 a1 = observed_law M2 a2` for
    all corresponding a1, a2; "same Q" is: `Pdo M1 X x1 Y y1 = Pdo M2 X x2 Y y2` for all
    corresponding pairs (x1, x2) and (y1, y2). `Identifiable` quantifies over E as well.
    Why faithful: P(M_1) = P(M_2) compares two functions on one domain, the assignments
    to V; E says that the two domains are the same, and the comparison through E is the
    pointwise comparison on that domain: on each observed vertex `vcast` along E is a
    bijection, every assignment of either model has corresponding assignments of the other
    and the laws read only the observed values (`prob_agree`; X and Y are observed). For
    the bow (R4) the two models have literally the same value sets, E is reflexivity and
    `vcast` is the identity, so the counterexample compares the laws as they stand.

48. **SP08 p. 1949: "The simplest such graph, known as the bow arc graph due to its shape,
    is shown in Fig. 1 (a)".** The figure has X → Y and the bidirected arc X ↔ Y. Reading
    taken: as a hidden-variable DAG (reading 12), the vertices 'I_3 with U = 0 latent,
    X = 1 and Y = 2, and the edges U → X, U → Y, X → Y; the effect is the one of {X} on
    {Y}. The U of the proof on p. 1967 ("U is a fair coin, and f_X(u) = u") is the latent
    vertex, whose value is its own fair background coin.

49. **Pearl09 eq. (25), p. 115: "P(Y = y|do(X = x)) = ∑_s P(Y = y|X = x, S = s)P(S = s)";
    SP08 p. 1949: "∑_z P(y|do(z))P(z|do(x))".** The formulas sum over the values of S (or
    Z, X) with the other values fixed. Reading taken (a representation, as reading 41):
    the values x and y are read off one assignment a (`Pdo M X a Y a`; the corollaries
    `backdoor_formula_xy`, `frontdoor_formula_xy` take two assignments x and y and use y
    with its value at X replaced by that of x); a sum over the values z of a vertex Z is
    a sum over the finite type `value M Z`, and the assignment "a with Z = z" is
    `upd a Z z` (R3's update of one coordinate); P(Y = y|X = x, S = s) is
    `cond M [set Y] [set X; S]` and P(S = s) is `prob M [set S]`, both read off that
    assignment. In the front-door formula the inner sum over x′ reads x′ from
    `upd (upd a Z z) X x′`, and P(z | x) reads x from a. `Pdo_agree` shows that P_x(y)
    reads only x on X and y on Y, so nothing is lost by the one-assignment form.

50. **The graphs of R5.** The brief names the back-door graph (Z → X, Z → Y, X → Y, all
    observed) and the front-door graph (X → Z → Y with a latent U → X, U → Y). Reading
    taken: the back-door graph is the Markovian graph of Pearl09 eq. (24), p. 113, with
    the single parent Z of X ("T is the set of direct causes of X"), which is also a parent
    of Y; it is SP08 Fig. 2 (c) and (d) without their bidirected arcs. The front-door
    graph is SP08 Fig. 2 (e) ("X → Z, Z → Y, X ↔ Y"; "The front-door criterion holds in
    the graph shown in Fig. 2 (e)", p. 1949) as a hidden-variable DAG, the arc X ↔ Y being
    the latent vertex U (readings 12, 48). Vertices are numbered so that every edge goes
    from a smaller to a larger number, which gives acyclicity (`acyclic_rank`, R4).
    Formulas (25) and (26) are proved on these two graphs only; the general theorem
    "criterion implies formula" for every graph would need the global Markov property
    and is not part of R5.

51. **Positivity in eqs. (25) and (26).** P(Y = y|X = x, S = s), P(z|x) and P(y|z, x′) are
    conditional probabilities, undefined where their conditioning event has probability
    0; Pearl09 and SP08 do not say what the formulas mean then. Reading taken (the
    owner's design: "in every model with a positive observed law", reading 18): the
    theorems assume `positive_law M`; every conditioning event is an event on observed
    vertices, so it has positive probability (`positive_prob`), and every denominator of
    R3's `cond` is nonzero. The formulas are not stated without positivity.

52. **Pearl09 Def. 2, p. 109: "When this happens, Q depends on P only, and should
    therefore be expressible in terms of the parameters of P"; SP08 p. 1949: "Whenever
    these three conditions hold, the effect of X on Y is identifiable".** Pearl09 states
    the direction "identifiable, hence expressible"; SP08 derives identifiability from the
    front-door expression. Reading taken: the converse direction, as SP08 uses it, is a
    theorem to prove in R4's sense, not an equivalence to assume: `frontdoor_identifiable`
    derives `Identifiable` from `frontdoor_formula`. The "parameters of P" that the formula
    uses are marginals P(x′) and conditionals P(z | x), P(y | z, x′) of the observed law,
    on observed vertices. Under reading 47 the two models' laws are compared at
    corresponding assignments; a marginal on observed vertices is a sum of the observed
    law over the values of the other observed vertices (`prob_marginal_sub`), and such a
    sum is carried from one model to the other by a bijection between the assignments
    that agree with a1 (resp. a2) outside the summed vertices (`transport`; the latent
    values are fixed, so the latent value sets, which may differ, play no role). The sums
    of the formula over the values of Z and of X are carried along E (`sum_vcast`).
    Positivity is used only through `frontdoor_formula` (reading 51); the transport of
    marginals and conditionals holds without it.

53. **SP08 Fig. 4, lines 2, 4, 7: "G_{An(Y)}", "C(G \ X)", "G_{S′}"; SP08 p. 1947: "We
    denote G_X to be the subgraph of G containing all vertices in X, and edges between
    these vertices".** Reading taken: the graph of each recursive call is an induced
    subgraph of the mixed graph of the original query, so it is written as a pair (G, V):
    the mixed graph G of the query, fixed through the recursion, and the vertex set V of
    the current subgraph; an edge of G_V is an edge of G with both ends in V (`rin`).
    G \ X is (G, V \ X), G_{An(Y)} is (G, An(Y)), G_{S′} is (G, S′); lines 3 and 4 call
    ID on the same G_V. G_{X̄} (line 3) changes the edges, not V (`bar`, reading 24).

54. **RERS Def. A.2, Suppl. p. 3 (latent projection), and SP08 Def. 1, p. 1943 (U).**
    Reading taken: as `CORPUS.md` section 2 states, the latent vertices of a corpus graph
    are SP08's background variables U and have no parents; its observed vertices are V.
    Under that condition the projection is computed directly (`projection`): a → b for an
    edge between observed vertices, a ↔ b for distinct observed vertices with a common
    latent parent. Why: a path whose inner vertices are latent has at its first inner
    vertex l a latent vertex without parents, so both its edges leave l; the path is
    a ← l → b (a bidirected arc), and a directed path with latent inner vertices is a
    single edge. Not proved in Rocq; the general projection is not formalized.

55. **Termination of ID (SP08 Fig. 4 does not state it).** Lines 3 and 4 call ID on the
    same graph, so the number of vertices does not decrease on every call. Reading taken:
    the recursion is by fuel, and the fuel is proved sufficient, not argued. The measure
    `mu V X = |V|² + |V \ X|` decreases on every call (`id_step_dec`): line 2 (V \ An(Y)
    ≠ ∅) and line 7 (S′ ≠ V, since C(G) has two c-components or more) shrink V, and
    |V′|² + |V′| < |V|² when |V′| < |V|; line 3 adds W ≠ ∅, W ⊆ V \ X, to X; line 4
    (k ≥ 2) replaces V \ X by one c-component S_i of G \ X, a proper subset since there
    is another one (`C_proper`). With fuel |V|² + |V| + 1 > `mu V X`, ID never runs out
    (`ID_total`, `ID_terminates`). The fuel is quadratic in the number of vertices, not
    linear, because of lines 3 and 4.

56. **SP08 Fig. 4, lines 5–7: "C(G) = {G}", "S ∈ C(G)", "(∃S′) S ⊂ S′ ∈ C(G)".**
    Reading taken: C(G) is the list of the districts of the vertices of G (RERS: "Tian
    and Pearl (2002) refer to districts in ADMGs as “c-components”", reading 25), each
    listed as the subsequence of V of its vertices. "C(G) = {G}" is read as "G has one
    c-component" (`size (C G V) <= 1`; V is nonempty since it contains Y). "S ∈ C(G)" is
    list membership: S, a c-component of G \ X, is a subsequence of V \ X and so of V,
    and two subsequences of V with the same vertices are equal. S′ is the first element of
    C(G) that contains S (`above`), the unique one by `district_eq` (reading 30). Line 4
    applies when C(G \ X) has two elements or more (reading 26); its c-components are
    taken in the order of their first vertex in V.

    *Line 5 (V4 response 5).* The test `size (C G V) <= 1` states "C(G) = {G}" (SP08
    p. 1952: "If the entire graph is a single C-component already, further problem
    decomposition is impossible"; "Line 5 fails because it finds two C-components, the
    graph G itself, and a subgraph S that does not contain any X nodes") under an
    invariant of the recursion (`theories/IdLine5.v`):
    * A single c-component is all of G: if `C G V = [:: S]`, S has exactly the vertices
      of V (`C_single`: each vertex v of V puts its district into C(G_V), `CP`, so that
      district is S, and v is in it, `district_self`). As C(G_V) lists vertex sets
      (reading 25), "C(G) = {G}" says that C(G_V) has one element.
    * C(G_V) is empty only when V is (`C_nonempty`), so on a nonempty V the test
      `<= 1` is `== 1` (`line5_test`).
    * The invariant: if Y is nonempty, Y ⊆ V and X ∩ Y = ∅ (reading 31), every recursive
      call has the same three properties, so V ⊇ Y is nonempty at every line 5. Line 2:
      V′ = An(Y)_{G_V} contains Y (`AnP`, ancestors are reflexive, reading 3), Y is
      unchanged and X′ ⊆ X. Line 3: V and Y are unchanged, and W is disjoint from Y, as
      Y ⊆ An(Y)_{G_{X̄}}. Line 4: the call for S_i has Y′ = S_i, a district of G_{V \ X},
      nonempty (it contains its vertex) and a subset of V (`C_in`), and X′ = V \ S_i is
      disjoint from it. Line 7: line 4 did not apply, and C(G_{V \ X}) is nonempty since
      V \ X ⊇ Y (`C_nonempty`), so it is a single S with the vertices of V \ X
      (`C_single`), and Y ⊆ S; S is joined by bidirected paths inside V \ X ⊆ V, so it
      lies in the district in G_V of each of its vertices, which is the S′ of `S'_of`;
      so Y ⊆ S′, and X′ ⊆ X. This argument is not a Rocq theorem, and no Rocq proof uses
      the invariant: `ID_total` holds on every input.
    * What `<= 1` covers that `== 1` would not: V = ∅ only, outside the invariant. With X
      nonempty, ID on V = ∅ fails at line 5 (`line5_empty`). With `== 1` it would pass
      line 6 (S = ∅ is not in C(G_∅) = ∅) and reach line 7 with S′ = ∅, a call on the
      same V = ∅ with X′ = ∅: the measure `mu` (reading 55) would not decrease, so
      `id_step_dec` would fail for that input (the call itself returns at line 1). So
      `<= 1` keeps every step decreasing on every input, and on input that satisfies
      reading 31 it gives the answers of `== 1`. The entry point does not test X and Y
      (reading 58); the corpus checker does (`CORPUS.md` section 4).

57. **SP08 pp. 1952–1953, ID on Fig. 3 (a): "Now C(G \ {X, W}) = {Y_1, W_2 → Y_2}, so
    we invoke line 4. Thus the original problem reduces to identifying
    ∑_{w_2} P_{x,w_1,w_2,y_2}(y_1)P_{w,x,y_1}(w_2, y_2)."** With the edges of Fig. 3 (a)
    as transcribed in `SOURCES.md` R6.6 (W_1 → X, X → Y_1, W_2 → Y_2, W_1 ↔ Y_1,
    W_1 ↔ W_2, X ↔ W_2, W_1 ↔ Y_2), G \ {X, W_1} has no bidirected arc, so C(G \ {X, W})
    has three c-components, {Y_1}, {W_2}, {Y_2}, not two; the text groups W_2 and Y_2,
    which needs an arc W_2 ↔ Y_2. The computed run (`fig3a_lines`: 3, 4, 2, 7, 2, 1, 2, 1,
    2, 6) follows the paper's run on {Y_1} (line 2, then line 7 on Fig. 5 (a), line 2,
    line 1), and makes two calls, for {W_2} (line 2, line 1) and for {Y_2} (line 2, line
    6), where the text has one, for {W_2, Y_2} (line 2, then line 1 on G_{W_2, Y_2}). The
    answer, identifiable, is the same either way: W_2 → Y_2 is unconfounded in
    G \ {X, W_1}, so the factors for {W_2} and {Y_2} multiply to P(w_2, y_2), the paper's
    P_{w,x,y_1}(w_2, y_2); with an arc W_2 ↔ Y_2 added the computed run would be
    3, 4, 2, 7, 2, 1, 2, 1, the paper's. The figure has been checked against the drawing:
    the main session read the vector drawing of SP08 p. 1951 (PDF page index 10) with
    pypdf 7.2.0 (node and label positions, path operators and their dash state, of
    panel (a)), and found the solid arrows W_1 → X, X → Y_1, W_2 → Y_2, the dashed
    two-headed arcs W_1 ↔ Y_1, X ↔ W_2, W_1 ↔ W_2, W_1 ↔ Y_2, and no arc between W_2 and
    Y_2. So the transcription in `SOURCES.md` R6.6 matches the drawn figure, and the
    computed run is the run of Fig. 4 on the figure as drawn. Reading taken: the
    transcription stands; the walk-through's "{Y_1, W_2 → Y_2}" groups W_2 and Y_2
    loosely, although no bidirected arc joins them, and its final answer is the same. It
    stays a reading, not a claimed erratum, until it is checked against published
    errata.

    *Alternatives (V4 response 6).* (i) The transcription of Fig. 3 (a) is right, and the
    walk-through groups W_2 and Y_2 loosely (taken); (ii) the figure has an arc
    W_2 ↔ Y_2 that the transcription misses, and the walk-through is exact; (iii)
    "C(G \ {X, W})" means the connected components of G \ {X, W_1} through directed edges
    as well (Y_1 alone, W_2 → Y_2), not SP08's c-components (Defs. 8–9, p. 1947, count
    only confounded paths).
    *Where it matters.* In the trace, not in the answer (`theories/IdReadings.v`). Under
    (i), C(G \ {X, W_1}) = {{Y_1}, {W_2}, {Y_2}} (`fig3a_C_XW1`), line 4 makes three
    calls, and the trace is 3, 4, 2, 7, 2, 1, 2, 1, 2, 6 (`fig3a_lines`). Under (ii), on
    the graph `fig3a_arc` (Fig. 3 (a) with a latent vertex for W_2 ↔ Y_2),
    C(G \ {X, W_1}) = {{Y_1}, {W_2, Y_2}}, line 4 makes two calls, and the trace is the
    paper's, 3, 4, 2, 7, 2, 1, 2, 1 (`fig3a_arc_lines`). Under (iii) line 4 would make
    (ii)'s two calls on the graph as drawn. All three answer "identifiable" (`fig3a_id`,
    `fig3a_arc_lines`), and the factors for W_2 and Y_2 agree: under (i) the calls return
    P(w_2) and P(y_2|w_2), whose product is (ii)'s P(w_2, y_2).

58. **SP08 p. 1952, caption of Fig. 4: "FAIL propagates through recursive calls like an
    exception"; line 4: "∏_i ID(s_i, v \ s_i, P, G)".** Reading taken: line 4 returns
    exactly when every call returns; the check evaluates all the calls (`all_some`) and
    answers false when one fails, which is the same Boolean as stopping at the first
    FAIL. The check does not test its input conditions (X and Y observed, disjoint, Y
    nonempty, reading 31); `id_case_check` assumes them, as the corpus guarantees, and
    the corpus checker (R7) tests well-formedness. Since V4 response 3, `id_case_check`
    tests one condition on its graph itself, that no latent vertex has a parent
    (reading 79).

59. **Pearl09 p. 106, Def. 1: "If S blocks *all* paths from X to Y".** A check that
    enumerates the paths is exponential in the number of vertices. Reading taken:
    d-separation stays R2's definition on paths with distinct vertices (reading 5); R7
    computes it by a search over walks (states: a vertex and whether the walk arrived
    with an arrowhead at it), proved to give the same answer (`dsepfP`, `dsepf_dsepb`).
    The search uses two helpers of no source: `iter_fix` (iterate, stopping at a
    fixpoint) and `reach_to` (the elements that reach a list along a relation), with
    their correctness theorems (`iter_fixE`, `reach_toP`). These are implementation
    choices for `vm_compute`, not readings of the papers.

60. **Pearl09 p. 106, Def. 1 (ii): "a collision node that is outside S and has no
    descendant in S"; RERS Suppl. pp. 2–3: "every collider on the path is an ancestor of
    C".** On a walk, a vertex may repeat, and cutting the closed walk between two visits
    creates a new node. Reading taken: an interior node of a walk is open when, as a
    collider, it is an ancestor of S (descendants reflexive, reading 4, so this is
    Pearl09's "not (outside S and no descendant in S)", lemma `op_blocks`) and, as a
    non-collider, it is not in S. With this, the node created by a cut is open
    (`junction`): the only hard case is a cut node that becomes a collider while both
    old nodes were non-colliders; then the closed walk leaves the vertex forward and
    returns backward, so it has a collider that is a descendant of the vertex, and an
    ancestor of S (`descend`). So every open walk between two distinct vertices shortens
    to an open path (`shorten_top`), and conversely a path is a walk.

61. **SP08 Fig. 4, p. 1952 (the sets An(Y)_G, An(Y)_{G_{X̄}}, C(G \ X), C(G) of each
    line).** R6's `id_step` writes each set where the line uses it, so one step computes
    An(Y) up to three times and C(G) twice, and `closure` always iterates |V| times.
    Reading taken (an implementation choice, not a reading of the paper): R7's
    `id_step_f` binds each set once, `closure_f` stops at its fixpoint, and the relations
    of the mixed graph are tabulated; `ID_fE` and `id_case_fastE` prove the result equal
    to R6's on every input, so the algorithm checked is R6's.

62. **`CORPUS.md` section 1: "Its number is also its first field, and the checker
    reports a case whose number field differs from its position as malformed".** The
    entry of a failure could carry the number field or the position. Reading taken: the
    position (which is the number the case must have), so that the failure list is in
    case order and its keys can be compared with the controls; a case with a wrong
    number field is malformed (reason 1).

63. **`CORPUS.md` sections 2 and 6: "the number of vertices, n ≥ 1"; "at most 3000 cases
    in each list, graphs of at most 12 vertices"; "each with at most 100 cases"; "every
    numerator and denominator at most 1000".** Reading taken: n ≥ 1 and n ≤ 12 are
    conditions on a graph and are checked (a graph outside them is malformed); the
    limits on the number of cases, on the chunk size and on the rationals are
    constraints on the exporter (Rocq's `nat` is unary), not conditions on a case, and
    are not checked: a larger corpus is checked all the same.

64. **`CORPUS.md` section 3: "`X`, `Y`, `Z`: pairwise disjoint sets of vertices of `g`
    (latent or observed)"; "the latent marks play no role here".** Reading taken: X, Y
    and Z are checked as vertex sets (strictly increasing, below n) and pairwise
    disjoint; the graph is checked as in section 2 (latent vertices a vertex set, none
    with a parent, no directed cycle), since a d-separation case has a graph; the answer
    ignores the latent marks (`cgraph` keeps them, `dsepf` does not read them).

65. **`CORPUS.md` section 6, the pass rule: "the version is 2, the counts equal the
    lengths of the lists, every case is well-formed, and the cases that disagree are
    exactly the controls".** Reading taken: the failure list holds one entry per case
    that is malformed (reason 1, computed false) or disagrees (reason 0), in case order,
    then one entry of kind 3 for a wrong version (number 0) and one for wrong counts
    (number 1), both with reason 1. The corpus passes when the keys (kind, number) of
    the failures equal the control list and every failure has reason 0. So a control
    that agrees, a control list that is not increasing, a malformed control, a wrong
    version and wrong counts all make the corpus fail. The controls are not an argument
    of the failure list's entries; `corpus_failures` takes them only to have the
    signature of the runner.

66. **`CORPUS.md` section 5, the formula cases (checked from unit R8).** Reading taken:
    in R7 every formula case is reported malformed, `(2, number, 1, expected, false)`, so
    that a corpus with a formula case cannot pass before the formula checker exists.

67. **`CORPUS.md` section 5.3: "Arithmetic is exact (rational)"; SP08 p. 1943: P(u) a
    probability.** The corpus check must compute, and the proofs speak of a number field
    R. Reading taken: the semantics is written once over a record of field operations
    (`fops`); the check instantiates it with Stdlib's `Q` (every result in lowest terms by
    `Qred`, equality by `Qeq_bool`), the proofs with any MathComp `numFieldType` R
    (`Rops`). The link to R3 (`px_def_Pdo`, `model_eval_spec`) is proved for R; that the
    `Q` instance computes the same rationals as R = ℚ is not a theorem here, it rests on
    the code being the same. Division by 0 is 0 in both (`Qdiv` and MathComp's `x / 0`).

68. **`CORPUS.md` section 5.2: a table's "entries < card(v)".** A value outside the value
    set cannot occur in a well-formed model, but the computation must be total. Reading
    taken: such a value is read as 0 (`clamp`), as R3's `inord` does in `cpcm`, so the
    computed solution and R3's agree on every input in range.

69. **`CORPUS.md` section 5.2: "The rationals sum to exactly 1".** Reading taken: a law
    is well-formed (`law_ok`) when it has `card(l)` entries with positive denominators,
    and its weights num · (D / den) over the least common multiple D of its denominators
    sum to exactly D (so the rationals sum to exactly 1, `law_sum1`). The background law
    is computed with binary naturals: P(u) is the product of the weights over the
    product of the D's (`weight_PuF`), and P_x(w) a sum of weights over the same
    denominator, which cancels in every quotient of an fP term.

70. **SP08 Def. 1, p. 1943: P(u) a probability distribution.** `cpcm` must be an R3
    model for every corpus model, also one whose law is malformed. Reading taken: a
    malformed law is replaced, in `cpcm` only, by the point mass at 0; the link theorems
    assume every law well-formed (as `formula_ok` checks), so the replacement is never
    used for a checked case.

71. **`CORPUS.md` section 5.2: "computed along any topological order; the result is
    unique because g is acyclic".** Reading taken: the order is computed by Kahn's rounds
    (`kahn`) and checked (`topo_ok`); one pass along it gives the solution
    (`one_pass_fix`). Should the check fail (it does not for an acyclic graph, but this
    is not used), n rounds of all equations are made, R3's own definition of the
    solution. Either way the result is R3's solution of M_x (`csol_sol`).

72. **`CORPUS.md` sections 5.3 and 5.4 as amended for R8 (the coordinator's format
    change): the free vertices W of f outside X ∪ Y, "at every w, not at one chosen
    w".** Reading taken: the environment (x, y, w) gives X the values x, Y the values y,
    W the values w, and 0 to every other vertex (never read: every vertex of an fP term
    is free or bound by an enclosing fSum). The free vertices are those of the fP terms
    not bound by an enclosing fSum (`free_vs`); they are observed by well-formedness of
    the fP terms (`formula_wf`), and `formula_ok` states it again. The answer is true when
    the two values are equal at every model and every (x, y, w).

73. **`CORPUS.md` 5.2 "every model is a model of g and positive", and the zero
    denominators (unit R8 brief: "every zero denominator met (fP or fDiv) is reported as
    reason 2").** Positivity can be checked before or after the evaluation, and a
    non-positive model may meet a zero denominator. In a positive model every P_x(w) on
    observed vertices is positive (the backgrounds that give (x, w) in M give it in M_x),
    so no zero denominator is ever met; zero denominators occur only in non-positive
    models. Reading taken: `formula_ok` checks everything but positivity, and a case
    that fails it is malformed (reason 1) without evaluation; otherwise every model is
    evaluated, and a zero denominator in any model, at any environment, gives reason 2
    (computed: whether the values agreed everywhere), whatever the positivity; otherwise
    a non-positive model gives reason 1; otherwise the case agrees or disagrees (reason
    0). So a zero denominator is reported as such, and a case with one never passes.

74. **Unit R8 brief: `formula_details`, "for each failing formula case one entry".**
    Reading taken: failing means well-formed and reason 0 or 2 (a malformed case has no
    meaningful values). The entry is at the first environment, in the order of the
    models and of the values (x, then y, then w, in mixed-radix order), at which a zero
    denominator is met or the values differ, or, for a control that agrees everywhere
    (expected false), at the first environment of the first model. The entry is
    `(case, model, [:: values of X, Y, W], (num, den), (num, den))` with every number an
    integer of Stdlib's `Z` (binary, so that large denominators stay cheap), the
    rationals in lowest terms (`q_pair`, from `Qred`); `Run.v` opens `Z_scope` before the
    last `Eval`, so they print as plain numbers.

75. **`CORPUS.md` 5.2: "A model is positive when P(v) > 0 for every assignment v of
    values to all observed vertices".** Reading taken: P(v) is the observed law, P_x(v)
    with X empty, over all observed vertices (`model_positive`); the latent vertices play
    no role in the assignment v.

76. **`CORPUS.md` 5.1: "In `fP Ys Zs Xs` the three sets are pairwise disjoint sets of
    observed vertices; [...] In `fSum Vs a` the set `Vs` is a set of observed
    vertices".** Reading taken: "set" means a vertex set of section 1 (strictly
    increasing, below n), so an unsorted set in a formula is malformed, as in the other
    case kinds; `fSum` with an empty set sums over the single empty assignment.

77. **Unit R8 brief: "the whole check must take a few minutes under vm_compute; prove
    any shortcut equal to the direct definition".** Evaluating `feval` at every
    environment repeats the inner sums of nested formulas once per outer value, and the
    exact rational arithmetic dominates the cost. Reading taken: the check computes, for
    every subformula, its table over its free vertices (`dpt`): an fP term from the
    marginals of the table of M_x for each value x of its do-set; a product or quotient
    from the tables of its two parts; a sum from the table of its body. Identical
    subformulas (as terms: `formula_eqb`) are tabulated once. The tables are value trees
    (`VTree.v`), read along one branch per vertex. The flag of a table entry is the flag
    of `feval`, so zero denominators met inside a sum at any value of its bound vertices
    are reported as before. `dpt_spec` proves every entry, at every environment in
    range, equal to `feval` and its flag; `model_eval_spec` is stated for the tables.

78. **SP08 Def. 4, p. 1945: "Paths or sets which are not d-separated are said to be
    d-connected."** With pairwise disjointness part of d-separation (reading 8), "not
    d-separated" could include sets that overlap. Two readings: (a) d-connection is the
    plain negation of d-separation, so overlapping sets are always d-connected; (b)
    d-connection, like d-separation, is a relation of pairwise disjoint sets, the
    negation taken among them. Reading taken (V4 response 2): (b), `dconnected G X Y S`
    is `disjoint3 X Y S` together with "not `blocks_all G X Y S`". Why: the sources use
    both words for the same kind of statement, about disjoint sets (RERS p. 344,
    Proposition 1; SP06 Def. 2, p. 3), and under (a) "X and X are d-connected" would hold
    in every graph, by the overlap alone, not by a path. So d-connection of overlapping
    sets is not defined: overlapping sets are neither d-separated nor d-connected
    (`overlap_neither`, `overlap_neither_collider3`), and for disjoint sets d-connection
    is exactly the negation of d-separation (`dconnected_dsep`). For single vertices,
    the sentence applies to paths and `dsep_vertices` as before.

79. **`CORPUS.md` section 2: "Since latent vertices have no parents, this is the latent
    projection of RERS Def. A.2 (Suppl. p. 3)"; RERS p. 344: "Given a DAG G with vertex
    set V ∪̇ L"; SP08 Def. 1, p. 1943 (U, the background variables, have no parents).**
    `projection` (MixedGraph.v) is the latent projection only when no latent vertex has
    a parent (reading 54); until V4 only the corpus well-formedness (`graph_ok`) checked
    that, not the ID entry point. On a graph that violates it, `projection` can drop a
    directed path through a latent vertex, and ID then answers on the wrong mixed graph
    (`latent_parent_rejected`: "identifiable" on a graph whose latent projection is the
    bow). Two ways to make the entry point refuse such input: (a) an `option bool`
    answer, `None` for a rejected input; (b) a separate validity function that every
    caller must test. Reading taken (V4 response 3): (a). `id_case_check g X Y` (and
    `id_case_fast`, equal to it) is `None` when `latent_exogenousb es L` fails, and
    `Some b` otherwise, b being R6's `id_check` (true: ID returns an expression; false:
    FAIL). Why (a): the rejection is part of the answer's type, so it cannot be read as
    "not identifiable" (`Some false`), and no caller can forget the test. The condition
    is R3's `latent_exogenous` on the corpus graph (`latent_exogenousbP`); the corpus
    excludes such graphs (`graph_ok` uses the same `latent_exogenousb`), so a well-formed
    case is never rejected (`graph_ok_accepted`, `id_ok_accepted`) and no corpus answer
    changes; the failure entry records the Boolean answer (`odflt false`), as before.
    The other input conditions (X and Y observed, disjoint, Y nonempty, reading 31; n,
    the edges and the vertex sets in range) are still left to the corpus checker
    (reading 58).
