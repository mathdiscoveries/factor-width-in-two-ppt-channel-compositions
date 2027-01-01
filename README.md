# Factor width in two-PPT-channel compositions

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

A real *diagonal-orthogonal covariant* (DOC) map on `M_d(ℂ)` is given by a triple `(A, B, C)` of real
`d × d` matrices: it sends `E_ii` to `diag(A[:, i])` and, for `i ≠ j`, `E_ij` to `B_ij E_ij + C_ji E_ji`.
The *factor width* `fw(X)` of a real positive semidefinite matrix `X` is the least integer `k ≥ 0` such that `X` is a
finite sum of matrices `v vᵀ` with at most `k` nonzero coordinates in each `v` (`fw(0) = 0`). The *TCP
width* of a triple is the least integer `k ≥ 0` such that it is a finite sum of atoms `(|x|²(|y|²)ᵀ, z z*, w w*)`,
`z_i = x_i y_i`, `w_i = x_i conj(y_i)`, with `x` and `y` together supported on at most `k` coordinates.
The empty decomposition has width zero, as does the single atom with `x = y = 0`.

This package proves in Lean 4 that the factor width of a real positive semidefinite matrix can be encoded
into the TCP width of the composition of two strictly PPT DOC channels, exactly whenever it is at least a
fixed integer `m`. Assuming Håstad's theorem, it also proves that factor width and this TCP width are
NP-hard to approximate within the factor `1 + 1/256`. With the all-ones matrices the encoding shows that
the largest TCP width of an entanglement-breaking composition of two PPT DOC maps of order `d` grows
linearly in `d`, and Lean proves this as well.

## Scope and Verified Claims

The package proves **6 of 6** compared theorems. They are stated in `Challenge.lean`, exported by
`Solution.lean` and listed in `comparator.json`. There is no `sorry` outside `Challenge.lean` and no
`native_decide`. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. `Verify.lean` prints
the axioms of the library declarations explicitly listed there.

One published result that Mathlib lacks is a hypothesis, a proposition without parameters:

- `HastadE3SAT`: Theorem 6.5 of Håstad, *Some optimal inapproximability results* (J. ACM 48, 2001): for
  every `0 < ε < 1/8` it is NP-hard to distinguish satisfiable formulas with three literals per clause from
  formulas with at least one clause in which every assignment satisfies at most a fraction `7/8 + ε` of
  the clauses.

A second published result that the written proof uses is not needed:

- `LPSRamanujan`: a restricted consequence of the construction of the Ramanujan graphs `X^{p,q}` of
  Lubotzky, Phillips and Sarnak (Combinatorica 8, 1988), for primes `p`, `q` congruent to `1` modulo `4`
  with `p` a square modulo `q` and `p² < q`. This excludes `2 √p < q ≤ p²` and the bipartite case.
  The proposition specifies the order, degree, eigenvalue bound and girth bound but omits
  connectedness and simplicity of the eigenvalue `p + 1`. The written proof takes its base graph from it. The
  statement is defined in `BaseGraph/Ramanujan.lean`. It is not part of `Challenge.lean`, no compared
  theorem assumes it, and the package does not prove it. The Lean proof builds another base graph (`exists_baseGraph`, see "How the proof goes").

In the theorems, `Φ₁ = docMap T₁` is applied last and `Φ₂ = docMap T₂` first; `T₁.comp T₂` is the triple
of `Φ₁ ∘ Φ₂`. A real DOC triple in the symmetric convention has symmetric `B`, `C` and the same diagonal in
`A`, `B`, `C`. A quantum channel has a positive semidefinite Choi matrix and preserves the trace; strictly
PPT means that the Choi matrix and its partial transpose are positive definite; entanglement breaking means
that the Choi matrix is a finite sum of `w w*` with product vectors `w`.

1. `docMap_comp` (no hypothesis). For every order `d` and all triples `T`, `S` of real `d × d` matrices,
   `docMap (T.comp S) = docMap T ∘ docMap S`. The triple `T.comp S` has population `T.A * S.A`, and its
   coherence matrices have the diagonal of `T.A * S.A` and off the diagonal the entries
   `T.B_ij S.B_ij + T.C_ij S.C_ji` and `T.B_ij S.C_ij + T.C_ij S.B_ji`. For triples `(A, B, B)` and
   `(D, E, E)` with `B`, `E` symmetric both are `2 B_ij E_ij`.
2. `encoding` (no hypothesis). There is an integer `m ≥ 3` such that for every `n ≥ 1` and every
   real positive semidefinite `n × n` matrix `X` there are real DOC triples `T₁`, `T₂` of order `2mn` in
   the symmetric convention such that `docMap T₁` and `docMap T₂` are strictly PPT quantum channels,
   `docMap T₁ ∘ docMap T₂` is entanglement breaking, the coherence matrices of `T₁`, of `T₂` and of
   `T₁.comp T₂` have factor width at most `m`, and the TCP width `w` of `T₁.comp T₂` satisfies
   `fw(X) ≤ w ≤ max(m, fw(X))`, with `w = fw(X)` when `fw(X) ≥ m`.
3. `linear_growth` (no hypothesis). There is an integer `m ≥ 3` for which the encoding of `encoding` holds
   and which has two more properties. For every `k ≥ m` there are real DOC triples of order `2mk` whose
   maps are strictly PPT quantum channels, whose composition is entanglement breaking and has TCP
   width exactly `k`, and whose composite coherence matrices have factor width at most `m`. For every
   order `d` the set `compWidths d` of the TCP widths of the entanglement-breaking compositions of two
   PPT real DOC maps of order `d` has a largest element `w`, a natural number with `w ≤ d`, and
   `⌊d/(2m)⌋ ≤ w` when `d ≥ 2m²`. The maps in `compWidths d` need not preserve the trace, and PPT means
   here that the Choi matrix and its partial transpose are positive semidefinite (`IsPPT`).
4. `fw_gap_np_hard` (assumes `HastadE3SAT`). Given a rational square matrix `X` and a natural number `k`,
   it is NP-hard under polynomial-time many-one reductions to distinguish `fw(X) ≤ k` from
   `fw(X) > (1 + 1/256) k`, under the promise that `X` is positive semidefinite.
5. `fw_gap_np_hard_ge` (assumes `HastadE3SAT`). For every natural number `kmin`, the problem of
   `fw_gap_np_hard` stays NP-hard under the promise that `X` is positive semidefinite and `k ≥ kmin`.
6. `doc_fw_encoding_gap_np_hard` (assumes `HastadE3SAT`). There is one integer `m ≥ 3` such that
   - the encoding of `encoding` holds with this `m`, without its last clause, that `w = fw(X)` when
     `fw(X) ≥ m` (which follows from the two bounds);
   - the problem of `fw_gap_np_hard` is NP-hard;
   - given two triples of rational `d × d` matrices and a natural number `k`, it is NP-hard under
     polynomial-time many-one reductions to distinguish TCP width at most `k` from TCP width greater than
     `(1 + 1/256) k` for the composite triple, under the promise that both triples are real DOC triples in
     the symmetric convention whose maps are strictly PPT quantum channels, that the composition of the
     two maps is entanglement breaking, that both coherence matrices of the composite triple have factor
     width at most `m`, and that `k ≥ m`.

The theorems assert only that such an `m` exists. The written proof takes the least prime `q > 17^198`
with `q ≡ 1 (mod 68)` and gives `2.52 × 10^735 < m < 2.71 × 10^735`. The Lean encoding uses
another base graph and does not compute its `m`.

## Encoding Conventions

- Factor width and TCP width take values in `ℕ∞`; they are `⊤` for a matrix that is not positive
  semidefinite and for a triple that is not a finite sum of atoms. "Greater than `(1 + 1/256) k`" is
  `(1 + 1/256 : ℝ≥0∞) * k < w`, so `⊤` counts as greater.
- Inputs are bit strings. A natural number is written in binary after its length in unary; a rational
  number in lowest terms by the sign of its numerator, the absolute value of the numerator and the
  denominator; a matrix entry by entry. An input of the factor-width problem is `(n, X, k)`, one of the
  TCP-width problem `(d, A₁, B₁, C₁, A₂, B₂, C₂, k)`. The input size is the length of this string.
- The written proof fixes the inputs and speaks of their binary length. The bit strings are defined in
  `Challenge.lean`: `natCode`, `ratCode`, `matCode`, `encFW`, `encDOCPair` and `encE3CNF`. So is the
  pairing code `pairCode`, which is injective but not prefix-free. Sections 0, 4 and 5 of the proof
  state the problems and do not contain the codes. They use the class NP without a definition; `InNP` in `Challenge.lean` defines it.
- `InTCP` and `tcpWidth` count the union of the supports of the two vectors of an atom, as Gulati, Nechita
  and Park do in *Factor widths and compositions of DOC maps*. Singh and Nechita, in *The PPT² conjecture
  holds for all Choi-type maps*, count the intersection. The two conditions "width at most `k`" agree for every `k ≥ 2`, and
  the least widths can differ below 2.
- The composition rule in `DOCTriple.comp` is Lemma 9.3 of Singh and Nechita, *Diagonal unitary and
  orthogonal symmetries in quantum theory*. Lemma 1.3 of the written proof states only the case in which the two coherence matrices of each triple are equal.
- Mathlib has no complexity classes. `InNP` and `PromiseNPHard` are defined from
  `Turing.TM2ComputableInPolyTime`: for every language of bit strings in NP there is a polynomial-time
  map whose values satisfy the promise, lie in the first case on the language and in the second case
  off it.

## How the proof goes

- *The base graph (Section 2.3 of the written proof, by another route).* The written proof takes an
  18-regular Ramanujan graph. Lean needs less: a finite graph without short cycles, with positive
  rational weights on its vertices and edges whose quadratic form is positive definite, such that the
  vertex weights have a sum less than `49/25` times that of the edge weights. Erdős's deletion method gives
  a graph without short cycles in which no choice of signs of the vertices makes the sum of the
  products over the edges less than or equal to `-1/36` times the number of edges (`BaseGraph.exists_edges`).
  Separation of a compact convex set from a closed convex cone then gives the weights
  (`BaseGraph.exists_weights`, `BaseGraph.exists_rat_weights`): if there were none, the functional would
  be a positive semidefinite matrix that random signs round to a forbidden choice
  (`BaseGraph.exists_signs`).
- *The seed (Section 2).* From the base graph a fixed object is built: a six-track lift of the graph, a
  rational positive definite coherence matrix, a rational `δ` with `0 < δ < 1`, and two seed triples. Let
  `V_δ` be the coherence matrix of the product of these triples, and let `𝒦` be the cone of finite sums of
  matrices `z zᵀ` with real vectors `z` of admissible support. The number `α` is the least nonnegative
  diagonal shift that puts `Q = V_δ + α I` in `𝒦`, and it is positive. So the matrix `Q` lies on the boundary
  of `𝒦`, and there is a nonzero symmetric matrix `W` whose supporting functional `Z ↦ Tr(W Z)` is nonnegative
  on `𝒦` and vanishes at `Q`. The proof of Theorem A uses `Tr(W Q) = 0` to cancel the seed's part `Q` of the
  diagonal blocks. Each support that generates the cone projects to at most twelve vertices of the
  base graph.
- *Theorem A (Section 3).* The matrix `X` is placed in a corner of a block construction around the seed.
  Atoms of width at most `max(m, fw(X))` give the upper bound. For the lower bound, any decomposition into
  atoms of width `k` is shown to put a matrix close to `X/(1 + tr X)` into `FW_k`; since `FW_k` is closed,
  `fw(X) ≤ k`.
- *Linear growth (`sources/linear-growth.md`).* Every vector in a decomposition of the all-ones matrix of
  order `k` is constant, so its factor width is `k`, and Theorem A gives composite TCP width exactly `k`. A
  direct sum of all three matrices of each triple with an identity block reaches the other orders. For the
  upper bound, a decomposition of the Choi matrix into product vectors is read as a sum of atoms, each
  of width at most `d` (`Growth.inTCP_of_isEntanglementBreaking`, one direction of Proposition 2.10 of Gulati,
  Nechita and Park, *Factor widths and compositions of DOC maps*, for real triples in the symmetric convention).
- *Theorem B (Section 4).* A formula is turned into a rational positive semidefinite matrix whose factor
  width is at most `k` when the formula is satisfiable and greater than `(1 + 1/256) k` when the formula
  has at least one clause and every assignment satisfies at most `15/16` of the clauses; the second case uses a dual witness.
- *Theorem C (Section 5).* The matrices of Theorem B are encoded by Theorem A with rational data, which
  needs a rational number between the shift `α` of the seed and `α + ρ`, for a given
  rational `ρ > 0`. It is found by a search over rational certificates in a fixed dimension instead of the
  Tarski–Seidenberg theorem that the written proof uses.
- *Polynomial time.* The maps are written in a calculus of polynomial-time functions. A map whose action on
  the codes is a function of the calculus has a polynomial-time Mathlib machine (`PolyTime.computable`),
  and every map on bit strings with such a machine belongs to the calculus (`polyTime_of_computable`),
  which is how the reduction from Håstad's theorem is
  composed with the maps.

`sources/lean-proof.md` matches every lemma of the written proof with the Lean theorem that proves it or
replaces it.

## Layout

- `Challenge.lean`, `Solution.lean`, `comparator.json`: statements, proofs and configuration for the
  comparator.
- `FactorWidthTwoPptChannelCompositions/Defs.lean`: the definitions, the same as in `Challenge.lean`.
- `Main.lean`: the six theorems.
- `Growth.lean`: linear growth.
- `Choi.lean`, `ChoiFacts/`: Choi matrices of DOC maps, PPT, channels, composition and entanglement
  breaking (Section 1).
- `PSDCone.lean`, `Cones.lean`, `ConeFacts/`: cones with prescribed supports, factor-width cones and TCP
  cones, closedness and Carathéodory bounds (Section 1).
- `Seed/`, `BaseGraph/`, `Lift/`, `Boundary/`: the seed (Section 2).
- `Encoding/`, `Encode/`, `Extract/`: Theorem A (Section 3).
- `Gap/`, `Lits/`, `Reduction/FWHard.lean`, `Reduction/Lits.lean`: Theorem B (Section 4).
- `Reduction/Channel.lean`, `Channel/`, `Reduction/Approx.lean`, `Approx/`: Theorem C (Section 5).
- `Stack.lean`, `Tree.lean`, `Feasible.lean`, `Arith.lean`, `Codec.lean`, `Simulate.lean`: polynomial-time
  functions and Turing machines.
- `Verify.lean`, `Sanity.lean`: printed axioms, and witnesses for the hypotheses and tests of the
  definitions.

## What This Work Adds

The new parts are the encoding of factor width, exact when `fw(X) ≥ m`, into the TCP width of an
entanglement-breaking composition of two strictly PPT DOC channels with coherence matrices of bounded
factor width, and, assuming Håstad's theorem, the NP-hardness under many-one reductions with the constant
gap `1 + 1/256`, for factor width and for TCP
width under the promises above. These statements were not found in the searches logged. The searches
were bounded, and some of the works below were read only as an abstract or a review.

The encoding also gives the linear growth of the largest TCP width of an entanglement-breaking
composition of two PPT DOC maps of order `d` (`linear_growth`). Section 6 of Gulati, Nechita and Park asks
for this growth rate. Here the coherence matrices are real; they allow complex Hermitian ones.

## Notes on the search log

The entries of the dated search log are kept as they were written, both in `sources/litsearch.md` and in the
finding's own log. Corrections are added at the end of each.
These notes apply to the entries of the same names in both.

- **Field A, restated claim.** The matrices of factor width at most `m` are the two complete coherence matrices
  of the composite triple, with their diagonal `diag(AD)`, not only their off-diagonal parts. Both are
  `diag(AD) + 2 B̊ ⊙ E̊`, where `B̊` and `E̊` are `B` and `E` with the diagonal set to zero.
- **Field B, mapping.** A Gram matrix of pure states, possibly subnormalized, has diagonal entries at most one.
  So for `k ≥ 1`, after multiplication by a positive number that makes every diagonal entry at most one, `X` is
  the Gram matrix of a `k`-learnable list of such states exactly when `fw(X) ≤ k`.
- **Field B, restated claim.** The width `w` satisfies `fw(X) ≤ w ≤ max(m, fw(X))`. Hence `w = fw(X)` when
  `fw(X) ≥ m`; for `fw(X) < m` only these bounds are stated.
- **C3.** For fixed `k` the polynomial-time algorithm solves the weak membership problem, with a precision
  `δ > 0`, for the matrices of trace at most one and factor width at most `k`: Johnston, Lovitz, Russo and
  Sikora, Section 6, with the semidefinite program (20).
- **C6.** Theorem 4.5 is stated on p. 11, and its proof is on pp. 11–12.
- **C7.** The ratios `17/16 - ε` for Max-Cut and `7/6 - ε` for Vertex Cover are lower bounds from NP-hardness
  (Theorems 8.2 and 8.1 of Håstad), not optimal constants. Of the problems listed in the entry, optimality is
  proved there for Max-E3-Lin-2, Max-E3-Sat and E4-Set Splitting.
- **C9.** The characterization of TCP width at most two by the envelope comparison matrix is for triples with a
  common diagonal whose DOC map is PPT.

## Prior Work and Antecedents

- **A. Lubotzky, R. Phillips, and P. Sarnak** (1988), *"Ramanujan graphs"* (`https://doi.org/10.1007/BF02126799`) — The written proof takes its base graph from their graphs X^{p,q} with p = 17. LPSRamanujan states, for all primes p and q congruent to 1 modulo 4 with p a square modulo q and p^2 < q, that a graph with the degree, eigenvalue and girth bounds of X^{p,q} exists, without requiring connectedness or simplicity of the eigenvalue p + 1. Lean neither proves nor assumes it: exists_baseGraph proves the step by an argument of its own.
- **P. Erdős** (1959), *"Graph theory and probability"* (`https://doi.org/10.4153/CJM-1959-003-9`) — The proof of inequality (4) there removes the edges of the short circuits from a random graph and keeps a bound on the independent sets. BaseGraph.exists_edges uses this deletion method, with a bound on the cuts in place of the independent sets.
- **Johan Håstad** (2001), *"Some optimal inapproximability results"* (`https://doi.org/10.1145/502090.502098`) — For 0 < eps < 1/8, NP-hardness of distinguishing satisfiable E3-CNF formulas from nonempty formulas in which at most a 7/8 + eps fraction of the clauses can be satisfied. It is the cited hypothesis HastadE3SAT of fw_gap_np_hard, fw_gap_np_hard_ge and doc_fw_encoding_gap_np_hard, used with eps = 1/16. Lean does not prove it.
- **Aabhas Gulati, Ion Nechita, and Sang-Jun Park**, *"Factor widths and compositions of DOC maps"* (`https://arxiv.org/abs/2612.34631`) — Theorem 5.8 and Corollary 5.9 give unbounded TCP width for entanglement-breaking compositions of two bistochastic PPT DOC channels, with composite coherence matrices of unbounded factor width and no encoding or complexity result. The written proof extends their Lemma 5.11 (a truncated distance kernel on a high-girth graph) to any decay rate and degree, and its base graph uses Ramanujan graphs as in their Proposition 5.13. Lean reworks the kernel for a weighted base graph (BaseGraph/TreeKernel, exists_baseGraph) and does not use Proposition 5.13. By their Proposition 2.10 a DOC map is entanglement breaking exactly when its triple is a finite sum of atoms (TCP). Growth.inTCP_of_isEntanglementBreaking proves the direction from entanglement breaking to atoms for real triples in the symmetric convention, which gives W(d) <= d in linear_growth. isEntanglementBreaking_of_inTCP proves the other direction for real triples, which encoding uses. InTCP and tcpWidth count the union of the two supports of an atom, as their Section 3.2 does. Their Section 6 asks for the growth rate of the largest width in dimension d, for which Corollary 5.9 gives a lower bound of order log d/log log d.
- **Aabhas Gulati, Ion Nechita, and Sang-Jun Park**, *"High Schmidt number in compositions of two PPT channels with diagonal orthogonal covariance"* (`https://hexagonmath.org/abs/2612.04934v2`) — Theorem A and Theorem B concern compositions that are not entanglement breaking and their Schmidt number. The seed adapts their proof of Theorem 4.1: the routing of the edges by binary digits (four tracks there, six here), the Laplacian of the strong edges, the lifted matrix with the cancellation in the trace, the population entries t and 1/t, and the two seed triples. The Lean modules Lift, Seed and Encode prove these steps for a weighted base graph.
- **Nathaniel Johnston, Benjamin Lovitz, Vincent Russo, and Jamie Sikora**, *"The complexity of perfect quantum state classification"* (`https://arxiv.org/abs/2510.20789`) — Theorem 21 proves NP-hardness of weak membership with inverse-polynomial precision in the set of complex Hermitian matrices of trace at most 1 and factor width at most k, by an oracle reduction from k-Clique. Section 6 decides this weak membership in polynomial time when k is a fixed constant. Neither gives a many-one reduction with a constant multiplicative gap.
- **Aram W. Harrow, Angus Lowe, and Freek Witteveen**, *"Randomized truncation of quantum states"* (`https://arxiv.org/abs/2510.08518`) — NP-completeness of weak membership in the set of complex density matrices that are convex mixtures of projectors onto k-sparse unit vectors, with k part of the input, by a Turing reduction from k-Clique; no constant multiplicative gap and no DOC channels.
- **Nathaniel Johnston, Shirin Moein, and Sarah Plosker**, *"The Factor Width Rank of a Matrix"* (`https://arxiv.org/abs/2405.11556`) — Factor-width-k rank of special matrices; Section 2.1 remarks that computing factor width seems difficult in general, without a hardness proof. Published/alternate record: https://doi.org/10.1016/j.laa.2025.03.016.
- **Satvik Singh and Ion Nechita**, *"The PPT² conjecture holds for all Choi-type maps"* (`https://arxiv.org/abs/2011.03809`) — Section 3 introduces PCP and TCP factor width, counting the intersection of the two supports of an atom, where InTCP and tcpWidth count the union. Theorem 4.5: the composition of two (conjugate) diagonal unitary covariant PPT maps is a pairwise completely positive pair of factor width at most two. Conjecture 5.1 (compositions of two PPT DOC maps are entanglement breaking) was disproved by Gulati, Nechita and Park. Published/alternate record: https://doi.org/10.1007/s00023-022-01166-0.
- **Tyler B. Hughes** (2026), *"Envelope Comparison Matrices and PPT-Squared Separability Criteria for Diagonal-Orthogonal Covariant Quantum Channels"* (`https://doi.org/10.5281/zenodo.24790874`) — An earlier preprint by the same author. A triple with a common diagonal whose DOC map is PPT has TCP width at most two exactly when its envelope comparison matrix is positive semidefinite. It does not encode a given matrix and has no hardness result.
- **Nathaniel Johnston, Benjamin Lovitz, Vincent Russo, and Jamie Sikora**, *"Sharp bounds for perfect quantum state classification beyond antidistinguishability"* (`https://arxiv.org/abs/2609.17411`) — Only the abstract was read. A Frobenius-norm sufficient condition and an entrywise l1 necessary condition for k-learnability; tractable criteria, not hardness results.
- **Erik G. Boman, Doron Chen, Ojas Parekh, and Sivan Toledo** (2005), *"On factor width and symmetric H-matrices"* (`https://doi.org/10.1016/j.laa.2005.03.029`) — Only the abstract and the zbMATH review were read. Factor width at most two coincides with symmetric H-matrices with nonnegative diagonal; bounds on factor width. No complexity result.
- **Siu On Chan, Dimitris Papailiopoulos, and Aviad Rubinstein** (2015), *"On the worst-case approximability of sparse PCA"* (`https://arxiv.org/abs/1507.05950`) — Only the abstract was read. For some constant eps > 0, NP-hardness of approximating the largest value of a quadratic form on sparse unit vectors within a factor 1 - eps. It is not about the width of a given matrix.
- **Satvik Singh and Ion Nechita** (2021), *"Diagonal unitary and orthogonal symmetries in quantum theory"* (`https://doi.org/10.22331/q-2021-08-09-519`, `https://arxiv.org/abs/2010.07898`) — Lemma 9.3 is the composition rule of DOC maps for complex triples with a common diagonal. docMap_comp proves this rule for all real triples, also without a common diagonal. Lemma 6.12 also states that a DOC map is entanglement breaking exactly when its triple is TCP, which Gulati, Nechita and Park recall as Proposition 2.10 of the paper on factor widths above.
- **Nathaniel Johnston, Shirin Moein, Rajesh Pereira, and Sarah Plosker** (2022), *"Absolutely k-Incoherent Quantum States and Spectral Inequalities for Factor Width of a Matrix"* (`https://arxiv.org/abs/2205.05110`) — Only the abstract was read. Criteria for small factor width in terms of eigenvalues.
- **Samuel Márquez González** (2026), *"Toroidal-Core Certificates for PPT-Squared Diagonal Orthogonal Covariant Channels"* (`https://arxiv.org/abs/2609.32979`) — Only the abstract was read. A sufficient condition for a composition of two DOC maps to be entanglement breaking.
- **Siddhartha Das, Stefan Bäuml, and Karol Horodecki** (2026), *"The composition of any two PPT channels is key breaking"* (`https://arxiv.org/abs/2612.02372`) — Only the abstract was read. The secret-key capacity of a composition of two PPT channels is zero.
- **Dogyoon Song and Pablo A. Parrilo** (2023), *"On approximations of the PSD cone by a polynomial number of smaller-sized PSD cones"* (`https://doi.org/10.1007/s10107-022-01795-7`) — Only a search extract of the abstract was read. Approximation of the cone of positive semidefinite matrices by smaller cones.
- **Walid Ben-Ameur** (2024), *"Subset Selection and the Cone of Factor-Width-k Matrices"* (`https://doi.org/10.1137/23M1549444`) — Only the abstract was read. Approximations of the cone of matrices of factor width at most k, used in subset selection.
- **Naomi Shaked-Monderer** (2027), *"On factor-width ranks"* (`https://doi.org/10.1016/j.laa.2026.09.011`) — Only the title and the publisher's record were read. By its title it concerns the number of summands in decompositions of bounded factor width.
- **Folklore**, *"Carathéodory's theorem, separation of a point from a closed convex set, Dirichlet's theorem on primes in arithmetic progressions and quadratic reciprocity"* (`https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679`) — Standard results used by the written proof. Lean uses their Mathlib versions (eq_pos_convex_span_of_mem_convexHull, geometric_hahn_banach_closed_point, Nat.exists_prime_gt_modEq_one, ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one) in ConeFacts.exists_few_of_sum (Carathéodory), exists_separating (separation) and BaseGraph.exists_lps_prime (Dirichlet and quadratic reciprocity). Gershgorin's theorem and the Tarski-Seidenberg theorem, also named by the written proof, are avoided.

The polynomial-time calculus (`Stack`, `Tree`, `Feasible`, `Arith`) is adapted from the package
*Polynomial-time minimum cuts over all time with one capacity change* (https://mathdiscoveries.org/results/one-capacity-change-on-the-whole-time-axis), and `Simulate` from the package
*Pythagorean-pair window graphs have the homomorphism behaviour of their real-line ratio graphs* (not published), both by the same author.

## Verification

```sh
lake exe cache get
lake build FactorWidthTwoPptChannelCompositions Solution
lake env lean FactorWidthTwoPptChannelCompositions/Verify.lean
```

Companion paper and page (the encoding theorem is `encoding`, linear growth is `linear_growth`, and the gaps are
`fw_gap_np_hard`, `fw_gap_np_hard_ge` and `doc_fw_encoding_gap_np_hard`): https://mathdiscoveries.org/results/factor-width-in-two-ppt-channel-compositions

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
