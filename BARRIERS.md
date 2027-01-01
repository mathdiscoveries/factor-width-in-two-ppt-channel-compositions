# Formalization Status (`FactorWidthTwoPptChannelCompositions`)

**Remaining barriers: 0. Three compared theorems assume one cited published result, and three assume none.**

All 6 compared theorems are proved in Lean 4 without `sorry` and without `native_decide`. They use only
the axioms `propext`, `Classical.choice` and `Quot.sound`.

| # | Compared theorem | Hypotheses | Status | Modules |
|---|---|---|---|---|
| 1 | `docMap_comp` | none | proved | `Choi`, `Main` |
| 2 | `encoding` | none | proved | `Seed`, `BaseGraph`, `Lift`, `Boundary`, `Encoding`, `Encode`, `Extract`, `Main` |
| 3 | `linear_growth` | none | proved | as for `encoding`, and `Growth`, `Cones`, `ChoiFacts` |
| 4 | `fw_gap_np_hard` | `HastadE3SAT` | proved | `Gap`, `Lits`, `Reduction/Lits`, `Reduction/FWHard`, `Main` |
| 5 | `fw_gap_np_hard_ge` | `HastadE3SAT` | proved | `Gap`, `Lits`, `Reduction/Lits`, `Reduction/FWHard`, `Main` |
| 6 | `doc_fw_encoding_gap_np_hard` | `HastadE3SAT` | proved | those of 2, 4 and 5, `Channel`, `Approx`, `Reduction/Channel`, `Reduction/Approx` |

## Cited hypotheses

`HastadE3SAT` is a published result that Mathlib lacks, a proposition without parameters defined in
`Challenge.lean` and registered in the package's statement audit.

- `LPSRamanujan`, defined in the library file `BaseGraph/Ramanujan.lean` and not in `Challenge.lean`, is not a hypothesis of any compared theorem, and the
  package does not prove it. It states that graphs with the degree, eigenvalue and girth bounds of the
  Ramanujan graphs `X^{p,q}` of A. Lubotzky, R. Phillips and
  P. Sarnak, *Ramanujan graphs*, Combinatorica 8 (1988), 261–277, exist for all primes `p`, `q` congruent to
  `1` modulo `4` with `p` a square modulo `q` and `p² < q`. This excludes `2 √p < q ≤ p²` and the
  bipartite case. The definition omits connectedness and simplicity of the eigenvalue `p + 1`.
  The written proof takes its base graph from it. The Lean proof builds another one
  (`exists_baseGraph`), with the deletion method of P. Erdős,
  *Graph theory and probability*, Canadian J. Math. 11 (1959), 34–38.
- `HastadE3SAT`: Theorem 6.5 of J. Håstad, *Some optimal inapproximability results*, J. ACM 48 (2001),
  798–859. The proof uses `ε = 1/16`.

The other standard results that the written proof quotes are proved from Mathlib or avoided:
Carathéodory's theorem, separation from a closed convex set, Dirichlet's theorem and quadratic
reciprocity come from Mathlib; Gershgorin's theorem is replaced by a Cauchy–Schwarz bound, and the
Tarski–Seidenberg theorem by a search over rational certificates in a fixed dimension.

## Adapted arguments

The seed adapts two works of A. Gulati, I. Nechita and S.-J. Park, and the upper bound of `linear_growth` uses a
statement of the first. They are antecedents and no hypotheses:
Lean proves what it uses of them.

- *Factor widths and compositions of DOC maps*, arXiv:2612.34631. The truncated distance kernel of
  Lemma 5.11 is reworked in Lean for the weighted base graph, with the value `-99/100` on edges
  (`BaseGraph/TreeKernel.lean`, `exists_baseGraph`). Proposition 5.13, on the Ramanujan graphs with
  `p = 17`, is used by the written proof only. The Lean proof does without it. Proposition 2.10 says that a DOC
  map is entanglement breaking exactly when its triple is TCP. `Growth.inTCP_of_isEntanglementBreaking` proves
  the direction from entanglement breaking to a sum of atoms for real triples in the symmetric convention.
  It gives `W(d) ≤ d` in `linear_growth`. `isEntanglementBreaking_of_inTCP` proves the other direction for
  real triples, and `encoding` uses it.
- *High Schmidt number in compositions of two PPT channels with diagonal orthogonal covariance*,
  hexagon:2612.04934v2, proof of Theorem 4.1. The routing of the edges by binary digits, the Laplacian of
  the strong edges, the lifted matrix, the entries `t` and `t⁻¹` and the two triples are reworked in `Lift/`,
  `Seed/` and `Encode/`, with six tracks and positive rational weights `b_v` on the vertices and `w_e` on the
  edges. The weights satisfy the positive-definiteness and strict weight-sum hypotheses of
  `Lift.exists_preSeed_of_edges`: the form `Σ_v b_v c_v² + 2 Σ_e w_e c_{s(e)} c_{τ(e)}` is positive for every real
  `c ≠ 0`, and `Σ_v b_v < 2(2θ - 1) Σ_e w_e`, where the witness matrix is `-θ` on every edge.

Two works of S. Singh and I. Nechita come before definitions of this package and before the compared theorem
`docMap_comp`. They add no hypothesis: Lean proves what it uses of them.

- *Diagonal unitary and orthogonal symmetries in quantum theory*, Quantum 5 (2021), 519, arXiv:2010.07898.
  Lemma 9.3 is the composition rule of DOC maps for complex triples with a common diagonal. `DOCTriple.comp`
  is this rule, and `docMap_comp` proves it for all real triples, also without a common diagonal.
- *The PPT² conjecture holds for all Choi-type maps*, arXiv:2011.03809. Section 3 introduces PCP and TCP
  factor width. Definition 3.2 bounds the support of the entrywise product of the two vectors of an atom, which is the intersection of their supports. `InTCP` and
  `tcpWidth` count the union, as Gulati, Nechita and Park do in arXiv:2612.34631. By their Remark 3.3 the two
  conditions "width at most `k`" agree for every `k ≥ 2`. The least widths can differ below 2.

An earlier preprint gives context only: T. B. Hughes, *Envelope Comparison Matrices and PPT-Squared
Separability Criteria for Diagonal-Orthogonal Covariant Quantum Channels* (2026),
https://doi.org/10.5281/zenodo.24790874. It characterizes TCP width at most two, for triples with a common
diagonal whose DOC map is PPT, by positive semidefiniteness of a comparison matrix.

## Outside the compared statements

- The theorems assert that an integer `m ≥ 3` exists. The written proof bounds its lift size by
  `2.52 × 10^735 < m < 2.71 × 10^735` for the least prime `q > 17^198` congruent to `1` modulo `68`.
  The Lean encoding uses a different base graph and a different lift. Its size is not computed, and no
  instance of the encoding is built.
- The runs of the verification script are outside Lean. Lean proves the prime and size bounds separately. No compared theorem
  uses them.
