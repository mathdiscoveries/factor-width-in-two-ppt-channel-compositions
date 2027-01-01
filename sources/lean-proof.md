# How the Lean proof follows the written proof

All names below are in the namespace `FactorWidthTwoPptChannelCompositions`; a prefix such as
`Gap.` or `Encode.` is a sub-namespace of it (so `Gap.no_core` is
`FactorWidthTwoPptChannelCompositions.Gap.no_core`). Section and lemma numbers are those of
`sources/proof.md`. "Proved" means that the Lean theorem states the written step; "replaced"
means that the Lean proof takes another route or proves less than the written step, and the row
says what Lean proves and why that is enough.

The six compared theorems are proved in `FactorWidthTwoPptChannelCompositions/Main.lean`:

- `docMap_comp` is `docMap_comp_eq` (Lemma 1.3).
- `encoding` takes a seed from `exists_seed` (Section 2, using `exists_baseGraph`) and applies
  `encoding_of_seed` (Theorem A for that seed), with `m` the order of the seed.
- `linear_growth` takes the same seed and applies `Growth.growth_of_encoding`, which proves the corollary
  of `sources/linear-growth.md` for every integer `m ≥ 3` with the property of `encoding`.
- `fw_gap_np_hard_ge` is `fw_gap_np_hard_ge_proof` (Theorem B with the promise `k ≥ kmin`,
  using `HastadE3SAT`), and `fw_gap_np_hard` is its case `kmin = 0`.
- `doc_fw_encoding_gap_np_hard` combines `exists_seed`, `encoding_of_seed`, `fw_gap_np_hard` and
  `tcp_gap_np_hard` (Theorem C for the seed), with one seed and so one `m` for all parts.

## Routes that differ from the written proof

1. **Lemma 1.6 is not used in the extraction.** The written proof of Claims 1 and 3 of Lemma 3.3
   multiplies the bounds (1) around a cycle and applies Lemma 1.6. Lean rounds real potentials to
   integer ones instead (`Extract.round_exists`), applied to `ℓ_u = -log X_u / log(1/t)` in
   `Extract.admissible_of_products`. Lemma 1.6 itself is proved separately
   (`Extract.exists_potential_iff_cycles`).
2. **Entrywise distances.** The written proof measures closeness in the Frobenius norm. The
   extraction (`extraction`) assumes that every coherence entry is within `t²` of `V_main` and
   concludes that every entry of `X̂ - X̄` has modulus at most `C₅ n⁴ τ / c₀²`, and Lemma 4.3(c)
   is proved in the entrywise form `yMat_no` (for a list `L` with `LitNo L` and length divisible by
   three, every `Z ∈ FW_K` has some entry that differs from that of `Y_φ` by at least
   `1/(81 N² + 1)`).
   Every entrywise bound gives the Frobenius bound up to a factor `N`, and the proofs of
   Theorems A and C only need the entrywise forms.
3. **No Tarski–Seidenberg theorem.** Step 3 of the map of Theorem C needs a rational
   `α' ∈ [α, α + t²]`, computable in time polynomial in `1/t`. The written proof uses that `α` is
   algebraic. Lean (`exists_alphaApprox`) instead fixes a decomposition of `Q = V_δ + α I` into
   `z zᵀ` with admissible supports and searches a grid of rational vectors that vanish wherever
   those `z` do, in a fixed dimension: the least diagonal-dominance certificate found is at least `α`
   (by the functional `W`, `Approx.alpha_le_of_cert`) and at most `α + 1/(j + 1)` for the grid
   of step `1/(K (j + 1))` (`Approx.exists_cand_certVal_le`).
4. **Lemma 4.3(a) through a projector.** Let `L` satisfy `LitNo L`, with `M` clauses and `k = 12M + 1`.
   For every real `w` with at most `K = k + ⌊k/256⌋` nonzero entries, `Gap.tMat_nonneg` proves
   `wᵀ T w ≥ 0` for `T = 81 P - e₀e₀ᵀ` with `P` the orthogonal projection onto the orthogonal
   complement of the range of `F`. It uses `Gap.no_core` (the estimate `|a| ≤ 8 e`, for the same `L`
   and `K`), with the signs `σ_i = sign(a u_i)` and no exceptional indices.
5. **The matrix `Y_φ` in the order of the slots.** `yMat L` is written in closed form for a list `L` of
   literals (slot `3c + r` holds literal `r` of clause `c`). Both proofs repeat the pair of a variable once
   for each of its occurrences. The written matrix groups these pairs by variable, and Lean orders them by
   slot, so the two matrices agree up to one permutation of rows and columns. The potentials `u` of
   Section 4, which are real, are indexed by `ℕ × ℕ` (`Gap.idxSet`). The weights sum to `12M`. Lean proves
   the bound `12` for the squared norms of the rows (`Gap.rowDot_self_bounds`), and the written proof
   uses the bound `36`.
6. **Base graph.** The written proof takes an 18-regular Ramanujan graph with `B = I + S/9` and
   `H = -4/5` on edges. `exists_baseGraph` gives a finite nonempty family of oriented edges on
   `n₀` vertices, determined by their ends, with positive rational weights `b_v`, `w_e`, whose form
   `Σ_v b_v c_v² + 2 Σ_e w_e c_{s(e)} c_{τ(e)}` is positive for every real `c ≠ 0` (in place of (B1)), a
   symmetric `H` with unit diagonal, `H = -99/100` on edges and `cᵀHc ≥ 0` for `c` supported on at most
   12 vertices (in place of (B2)), and `Σ b_v < 2(2 · 99/100 - 1) Σ w_e` (in place of (B3)). No degree
   is fixed. Its steps are:
   - `BaseGraph.exists_edges`: for every `g` and `0 < c < 1` there are `N ≥ 1` and a finite nonempty family
     `I` of pairs of distinct points of `Fin N`, no two of them equal, such that
     `Σ_i x_{s(i)} x_{t(i)} > -c|I|` for all signs `x`, and every cycle of the graph with these edges is
     longer than `g`. Of `m = DN` random pairs, we remove those whose indices occur first in a closed
     chain of at most `g + 2` distinct pair indices (the deletion method of Erdős, *Graph theory
     and probability*, 1959). The averages are finite sums over all choices.
   - `BaseGraph.exists_signs`: a real positive semidefinite `P` with diagonal at most `1` and
     `P_{s(i)t(i)} ≤ -24/25` at finitely many pairs `(s(i), t(i))` with `s(i) ≠ t(i)` gives signs with
     `Σ_i x_{s(i)} x_{t(i)} ≤ -|I|/36`. The proof uses random signs, the second and fourth moments and
     a cut-off at `±3`.
   - `BaseGraph.exists_weights`, `BaseGraph.exists_rat_weights`: finitely many pairs with
     `s(i) ≠ t(i)`, at least one, and `Σ_i x_{s(i)} x_{t(i)} > -|I|/36` for all signs have weights
     `b ≥ 0`, `w ≥ 0` with sums `48/25` and `1` and a nonnegative form, by separation of a compact
     convex set from a closed convex cone and `BaseGraph.exists_signs`; a small increase makes the weights
     positive and rational and the form positive definite, with `Σ b_v < (49/25) Σ w_i`.

   Lemma 2.1 is proved for vectors supported on at most `s` vertices, with the constant
   `(1 - α²)/(2 + 2α²s)` instead of `β(α, Δ)`, so no bound on the degrees is needed. Lemma 2.2 groups
   the points of `S` by breadth-first trees instead of one forest, which needs every cycle longer than
   some `N ≥ 4(s - 1)R` instead of girth larger than `kR`. `BaseGraph.exists_lps_prime`, `BaseGraph.girth_of_logb`
   and `BaseGraph.posDef_one_add_smul_adj` prove steps of the written route that the main theorems do not use.
7. **Six-track lift.** The lists `ℓ_j` are replaced by lexicographic keys
   `(i, τ mod 2^j, s, τ)`; the lift is made for positive rational weights, `b_v` at the root of `v`
   and `w_e` at the weak edge of `e`, and the form on fibre-constant vectors is
   `Σ_v b_v c_v² + 2 Σ_e w_e c_{s(e)} c_{τ(e)}`, which is `cᵀBc` in the case of the written proof
   (`b_v = 1`, `w_e = 1/9`); `Lift.exists_preSeed_of_edges` assumes that this form is positive for every real
   `c ≠ 0` and that `Σ b_v < 2(2θ - 1) Σ w_e`, where `H = -θ` on every edge; `h = n₀` binary digits are
   used. `E ≻ 0` (Lemma 2.5) is proved by compactness instead of the eigenvalue estimate.
8. **Carathéodory with `5 d²`.** `GInTCP.exists_few` gives at most `5 d² + 1` atoms (the real
   dimension of a real matrix with two complex matrices), not `3 d²`; the extraction only needs
   some bound polynomial in `d`.
9. **Inputs without clauses.** The reductions of Theorems B and C send a list of literals with no
   clause to a fixed instance in the first case (`Lits.fwInst_of_eq_zero`,
   `Channel.idPair_props`); the written proof does not treat this degenerate input.
10. **Copies.** Theorem B uses `kmin + 1` copies of the formula (so at least one), and Theorem C
    uses `m` copies.

## Table

### Section 1

| Written proof | Lean | Status |
|---|---|---|
| §1.1, `fw` is attained and `fw X ≤ k ↔ X ∈ FW_k` | `fw_le_iff`, `tcpWidth_le_iff` | proved |
| §1, empty TCP decomposition | `Sanity.tcpWidth_empty` | proved for the zero triple in every dimension using zero atoms in the sum |
| §1.1, PSD matrices are in `FW_n`; elements of `FW_k` are PSD | `GFW_of_posSemidef`, `GFW_of_posSemidef_support`, `GFW.posSemidef` | proved |
| §1.1, invariance of `fw` under positive multiples and diagonal congruence | `GFW_smul_iff` (`c > 0`), `GFW_diag_congr_iff` (positive diagonal) | proved |
| Lemma 1.1(a) | `re_gram_mem_GFW` | proved |
| Lemma 1.1(b) | `isClosed_supportCone`, `isClosed_GFW`, `GFW_eq_supportCone`, `GFW_add_mem`, `GFW_smul_mem` | replaced: closedness is proved by Carathéodory's theorem, which makes the trace-one slice of the cone a finite union of compact images, instead of extracting convergent subsequences of the pieces `Z_S`; the conclusion (closed convex cone) is the same, for any family of supports closed under subsets |
| Lemma 1.1(c) | `ConeFacts.re_star_dotProduct_mulVec_nonneg`, `ConeFacts.im_star_dotProduct_mulVec_eq_zero` (symmetric `T`), `trace_mul_nonneg_of_GFW` | proved |
| Separation from a closed convex cone (§6, used in §2.8 and §3.5) | `exists_separating` | proved, from Mathlib's `geometric_hahn_banach_closed_point` |
| Lemma 1.2(a) | `ChoiFacts.choi_sub_posSemidef_iff`, `partialTranspose_choi` | proved, for every real `c` |
| Lemma 1.2(b) | `ChoiFacts.choi_ppt_iff`; the direction used is `choi_posSemidef_of` | proved |
| Lemma 1.2(c) | `ChoiFacts.trace_docMap_iff`; the direction used is `trace_docMap_of_colSum` | proved |
| The completely depolarizing channel and mixing | `ChoiFacts.docMap_deltaTriple`, `ChoiFacts.choi_deltaTriple`, `ChoiFacts.partialTranspose_choi_deltaTriple`, `ChoiFacts.docMap_mixDelta` | proved |
| Lemma 1.3 | `docMap_comp_eq` | proved for all triples; the population `P = AD` is part of the definition `DOCTriple.comp`, and for `i ≠ j` and triples `(A, B, B)`, `(D, E, E)` with `B`, `E` symmetric its two coherence entries both simplify to `V_ij = 2 B_ij E_ij` |
| Lemma 1.4(a) | `isEntanglementBreaking_of_inTCP` (via `ChoiFacts.isEntanglementBreaking_of_atoms`) | proved |
| Lemma 1.4(b) | `ConeFacts.GInTCP.coherence_mem_GFW`, `ConeFacts.atom_population_le_of_atoms`, `ConeFacts.GInTCP.exists_atoms_population_le` | proved: the second theorem bounds every atom of a given decomposition, and the third gives a decomposition with these bounds |
| Lemma 1.4(c) | `GInTCP.exists_few` | replaced: at most `5 d² + 1` atoms instead of `3 d²` (route 8) |
| Lemma 1.4(d) | `GInTCP_diag` | proved, without `d ≥ 2`, by the atoms `a(√N_ab e_a, e_b)` for all `a, b` |
| Lemma 1.4(e) | `GInTCP_smul` (`c ≥ 0`) | proved |
| Lemma 1.5(a) | `ChoiFacts.docMap_diagonal_conj`, `ChoiFacts.diagonal_conj_docMap` | proved, for any real `g` |
| Lemma 1.5(b) | `GInTCP_filter_iff`, `GFW_diag_congr_iff` (positive `g`) | proved |
| Lemma 1.6 | `Extract.exists_potential_iff_cycles`; `Extract.admissible_iff_cycles` for §2.7 | proved |

### Section 2

| Written proof | Lean | Status |
|---|---|---|
| Lemma 2.1 | `BaseGraph.quadForm_treeKernel`, `BaseGraph.treeKernel_eq`, `BaseGraph.treeKernel_lower` | replaced: for a rooted forest given by a parent map and a depth, `α² < 1` and `x` supported on a set of at most `s` vertices, Lean proves `(1 - α²)|x|² ≤ (2 + 2α²s) xᵀKx`, and that the entry of `K` at two vertices with a common ancestor is `(-α)^(i + j)`, where `i` and `j` are their numbers of steps up to the deepest one; the constant `(1 - α²)/(2 + 2α²s)` replaces `β(α, Δ)`, by Cauchy–Schwarz on the inverse formula instead of Gershgorin's theorem |
| Lemma 2.2 | `BaseGraph.quad_witness_nonneg` | replaced: if `0 ≤ α < 1`, every cycle is longer than `N`, `(s - 1)α^{R+1}(2 + 2α²s) ≤ 1 - α²` and `4(s - 1)R ≤ N`, then `cᵀHc ≥ 0` for every `c` supported on a set of at most `s` vertices. The margin `I/146` is not stated; only `H[S] ⪰ 0` is used. The empty support forces `c = 0`. For nonempty supports the points are grouped by breadth-first trees (route 6) |
| §2.3, the prime `q` (Dirichlet's theorem, quadratic reciprocity) | `BaseGraph.exists_lps_prime`, `BaseGraph.girth_of_logb` | replaced by existence without minimality, with `q > 17^800`, from Mathlib's `Nat.exists_prime_gt_modEq_one` and `ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one`; a natural number `L ≥ 2 log₁₇ q` is then greater than `1452`. The main theorems do not use this (route 6) |
| §2.3, (B1) | `exists_baseGraph`, `BaseGraph.posDef_one_add_smul_adj` | replaced: `exists_baseGraph` gives weights with a positive definite form (route 6). `posDef_one_add_smul_adj` proves `I + S/9 ≻ 0` for a symmetric real `S` whose eigenvalues are `18` or of modulus at most `2√17`; the main theorems do not use it |
| §2.3, (B2) and the base graph | `exists_baseGraph` | replaced: a weighted graph from the deletion method and a separation argument instead of the Ramanujan graph (route 6), with `H = -99/100` on edges and `H[S] ⪰ 0` for `|S| ≤ 12` in place of `H[S] ⪰ I/146` |
| §2.3, (B3) | `exists_baseGraph`, `Lift.Pt.trace_eq`, `Lift.exists_preSeed_of_edges` | replaced: in place of `Tr(H U(B)) = -n₀/5`, `exists_baseGraph` gives `Σ b_v < 2(2θ - 1) Σ w_e` for `θ = 99/100`, which is what `exists_preSeed_of_edges` asks for (route 7) |
| §§2.3 and 2.9, the explicit prime and size calculations | `BaseGraph.q₀_prime`, `BaseGraph.paper_size`, `BaseGraph.explicit_size` | proved for the formulas in the written proof. Repeated squaring verifies the congruence modulo `q₀`. Multiplicative order bounds every prime divisor below by `2^791 + 1`. At the least prime above `17^198` congruent to `1` modulo `68`, the vertex count lies strictly between `3.85 × 10^730` and `4.13 × 10^730`, the height is 2427 or 2428, and `2.52 × 10^735 < m < 2.71 × 10^735`. At `q₀` the height is 2428 and `2.702 × 10^735 < m < 2.703 × 10^735`. These are separate from the encoding in route 6 |
| §2.4, the six-track lift | `Lift.Pt`, `Lift.Pt.trackData` | replaced: lexicographic keys instead of the lists `ℓ_j` (route 7) |
| Lemma 2.3 (O1), (O3) | `Lift.Pt.order1`, `Lift.Pt.order3` | proved |
| Lemma 2.3 (O2) | `Lift.TrackData.no_common` | proved, from (O3) |
| Lemma 2.4 | `Lift.TrackData.fwd_not_mem`, `Lift.TrackData.not_fwd_fwd` | proved |
| §2.5, the exponents `a` | `Lift.TrackData.abs_expo_le`, `Lift.TrackData.expo_anti`, `Lift.TrackData.expo_eq_zero` | proved |
| Lemma 2.5, `E ≻ 0` | `Lift.Pt.exists_posDef` | replaced: compactness instead of the eigenvalue estimate (route 7); Lean proves that some rational `σ > 0` gives `E ≻ 0` |
| Lemma 2.5, PPT of the seed triples | `Encode.encOuter_ppt`, `Encode.encInner_ppt` | replaced: Lean proves the PPT conditions of Lemma 1.2(b) for the triples `Ô`, `Î` of Section 3.1, whose diagonal blocks on the main coordinates are the seed triples; `λ_min(L) = δ` is not stated, the positivity of `L̂` being proved with them (`Encode.encL_mem`) |
| §2.6, `V ⪰ E ≻ 0` | `Encode.seedV_sub_E_posSemidef` | proved (`V_δ - E` is positive semidefinite) |
| Lemma 2.6(a) | `Encode.P_le`, `Encode.P_ge` | replaced: the upper bound `P_uv(t) ≤ col_v t^{h_uv}` is proved for `0 < t ≤ 1`; for the lower bound Lean proves, for `t > 0`, `|E_zv| t^{h_uv} ≤ P_uv(t)` for one `z` with `E_zv ≠ 0`, which is one term of `coef_uv` and is what the proofs use |
| Lemma 2.6(b) | `Lift.TrackData.tab_le`, `Lift.TrackData.tab_attained`, `Lift.TrackData.neg_one_le_tab`, `Encode.h_le_a`, `Encode.h_nonpos`, `Encode.h_abs` | proved |
| Lemma 2.6(c), (d) | `Lift.TrackData.tab_eq_one`, `Lift.TrackData.neg_one_le_tab`, `Lift.TrackData.not_cycle` | (c) proved; (d) replaced: `not_cycle` does not state `h_uv + h_vw + h_wu ≥ 1`, but that no integer potential `q` satisfies `h_uv ≤ q_u - q_v`, `h_vw ≤ q_v - q_w` and `h_wu ≤ q_w - q_u`, which is what Lemma 2.7 needs |
| §2.7, admissible sets, subsets and pairs | `Boundary.admissible_subset`, `Boundary.admissible_of_subset_pair`, `Approx.admissible_pair` | proved |
| Lemma 2.7 | `Lift.TrackData.card_image_track_le`, `Lift.TrackData.card_image_le` | proved, by checking the orders of three points of different fibres |
| §2.8, the trace identity and the choice of `δ` | `Lift.Pt.trace_eq`, `Lift.exists_preSeed_of_edges` | replaced (route 7). With `σ > 0`, positive weights, unit diagonal and `H = −θ` on each edge in both directions, the trace is `Σ b_v − 2(2θ − 1) Σ w_e − δQ`, where `Q` is the sum of twice the lifted witness entry times the transposed coherence entry over off-diagonal positions. For `M = 2(2θ − 1) Σ w_e − Σ b_v > 0` the construction takes rational `0 < δ < 1` with `δ(abs(Q) + 1) < M`. Strict negativity suffices. Neither the margin `n₀/10` nor the identity for arbitrary symmetric unit-diagonal witnesses is needed |
| §2.8, `𝒦` is a closed convex cone, `H̃` is nonnegative on it, `V ∉ 𝒦` | `Boundary.trace_nonneg_of_mem`, `Lift.form_comp`, `isClosed_supportCone` | proved |
| §2.8, shifting into the cone | `Boundary.exists_add_smul_one_mem` | replaced. For the downward-closed support family containing all pairs, separation gives some nonnegative shift of each symmetric matrix into the cone. The off-diagonal row sums alone would not suffice for a negative diagonal |
| Lemma 2.8 | `exists_seed_of_preSeed`, `Boundary.exists_limit_functional`, `Boundary.re_quad_nonneg`, `Boundary.norm_sq_mulVec_apply_le` | replaced. The construction takes the least nonnegative shift, proves it positive and obtains the supporting functional by normalizing the approximating functionals by their largest absolute entry. The resulting seed has the same order as the pre-seed and records a real shift with cone membership and the functional conditions. Lean omits algebraicity |
| §2.9, the fixed data | `Seed`, `exists_seed`, `exists_alphaApprox` | replaced. Lean gives existence of a seed with `m ≥ 3`, without the size estimate. The rational approximation from above uses the grid argument of route 3, independent of algebraicity |

### Section 3

| Written proof | Lean | Status |
|---|---|---|
| §3.1, the triples | `encA`, `encL`, `encR`, `encD`, `encE` | definitions |
| Lemma 3.1(a) | `Encode.encOuter_ppt`, `Encode.encInner_ppt`, `Encode.encL_mem`, `Encode.encE_mem`, `Encode.encV_mem` | replaced: Lean proves that both triples are real PPT triples and that `L̂`, `Ê`, `V̂` lie in `FW_m`, so they are positive semidefinite; `L̂ ≻ 0` and `Ê ≻ 0` are not stated, and the later steps do not use them |
| Lemma 3.1(b) | `Encode.encP_eq`, `Encode.mainAD_same`, `Encode.mainAD_diff`, `Encode.mainAD_pp_ge`, `Encode.encV_diag`, `Encode.encV_off` | proved, except the entry of (iii) at `((a,p),(b,p))` for `a ≠ b`, which is replaced: Lean proves only that it is at least `s`, and this is enough |
| Lemma 3.2(a) | `Encode.blockForm_mem_GFW`, `Encode.sdd_mem_GFW` | replaced: each coherence block is written as a positive semidefinite part on `m` coordinates plus a diagonally dominant part, instead of applying the spectral decomposition to each block; the conclusion (factor width at most `m`) is the same |
| Lemma 3.2(b) | `Encode.encT_inTCP` (with `Encode.GInTCP_real_atoms`) | proved, for `k ≥ 2` |
| Lemma 3.3 | `extraction` | replaced: entrywise closeness and an entrywise conclusion (route 2), the rounding lemma instead of Lemma 1.6 (route 1), and the constants `τ₀ = 1/(2 C₀^m)` and `C₅ = C_W²(C₁ + 1)` with `C_W = 1 + Σ|W_ij|` |
| Lemma 3.3, Claims 1–3 and the support condition of §3.5 | `Extract.admissible_crop`, `Extract.cross_exclusion`, `Extract.admissible_crop_insert`, `Extract.crop_allowed` | proved. The fourth-power contradiction applies to any two surviving non-pivots in different blocks, even if a pivot survives. Under the within-block and cross-block population bounds, `τ > 0`, `C ≥ 1`, `C^m τ < 1` and a support union of size at most `k`, the cropped main support is `KAllowed` |
| Lemma 3.3, cropping, the Gram matrix `G`, (4) and the conclusion | `Extract.norm_crop_gram_sub_le`, `Extract.sum_W_vMain_off`, `Extract.sum_W_vMain_diag`, `Extract.gram_step`, `Extract.final_arith` | proved (entrywise) |
| Lemma 3.4(a) | `Encode.mix_props`, `Encode.outerBase_ppt`, `Encode.innerBase_ppt`, `mixDelta_props` | replaced: Lean proves that the mixed maps are real DOC channels whose Choi matrices and partially transposed Choi matrices are positive definite; the lower bound `(ε/d) I` is not stated, and the later steps do not use it |
| Lemma 3.4(b) | `Encode.noise_bounds`, `Encode.compCoh_eq`, `Encode.comp_reindex` | proved, with the entrywise factor `2 c_i D̂_ij + 4 f_j`, which is at most `M₀`, in place of `M₀` |
| Lemma 3.4(c) | `Encode.mixCoh_outer_mem`, `Encode.mixCoh_inner_mem` | proved |
| Corollary 3.5(a) | `Extract.re_quad_dualL_nonneg`, `Extract.trace_dualL_mul_nonneg` | proved, with the hypothesis `k ≥ 1` (which the written proof uses when it says that 1-sparse vectors are `k`-sparse) |
| Corollary 3.5(b) | `Extract.trace_dualL_mul_vMain` | proved |
| Corollary 3.5, the consequence and its converse | `Extract.mem_FW_of_vMain_mem_encCone` (for symmetric `X̄`, `γ > 0`, `k ≥ 1`), `Extract.vMain_mem_encCone`, `Extract.vMain_mem_encCone_max` | proved; the converse holds already with `r` in place of `max(r, a_max)` |
| Theorem A | `encoding_of_seed`, from `encode_constants` (which assembles Lemmas 3.1–3.4 in `Encode.encodingProps_of`) | proved; `X̄ = X/(1 + tr X)`, `ν = 0`, `α' = α`, real square roots for the filters, and `τ` small enough that no matrix within the error of `X̄` lies in an `FW_k` that does not contain `X̄`, so that every such matrix has factor width at least `fw(X̄)` (closedness of `FW_k`) |

### Section 4

| Written proof | Lean | Status |
|---|---|---|
| §4.1, formulas to literal lists and the source problem | `length_litList`, `litSatisfiable_of_satisfiable`, `litNo_of_no`, `promiseNPHard_of_lits`, `Lits.parseLits_encE3CNF`, `Lits.polyTime_parseLits` | proved from `HastadE3SAT` with `ε = 1/16` |
| §4.2, `Y_φ = f fᵀ + L R Rᵀ`, PSD, entry bounds, `(Y_φ)_00 = 1` | `Gap.yMat_real_eq`, `yMat_posSemidef`, `yEntry_diag`, `yEntry_zero_zero` | replaced: per-slot layout (route 5); instead of `|(Y_φ)_xy| ≤ 432M + 1` for all entries, Lean proves `0 ≤ (Y_φ)_xx ≤ 144M + 1` for the diagonal entries, which is what the normalization by `y` in Theorem C needs |
| Lemma 4.1(a) | `Gap.lemma41a` | proved |
| Lemma 4.1(b) | `Gap.lemma41b` | proved, in the per-slot layout |
| Lemma 4.1(c) | `Gap.lemma41c` (`Gap.yesSign_clause`) | proved |
| Lemma 4.2 | `Gap.yes_of_signs`, `Gap.lemma41b`, `Gap.yMat_yes'`, `yMat_yes` | replaced in the per-slot layout. Given signs annihilated by every clause row, `yes_of_signs` decodes a satisfying assignment by contraposition of `lemma41b` in each clause. Signs extend arbitrarily outside the index set. Then `yMat_yes'` constructs signs for its decomposition. The wrapper `yMat_yes` starts with a satisfiable list of length divisible by three |
| Lemma 4.3(a) | `Gap.no_core`, `Gap.tMat_nonneg` | replaced: route 4 |
| Lemma 4.3(b) | `Gap.trace_tMat_yMat` | proved (`Tr(T Y) = -1`) |
| Lemma 4.3(c) | `yMat_no`, with `Gap.abs_pMat_le` | replaced: entrywise form (route 2) |
| Theorem B, copies | `length_litCopies`, `litSatisfiable_copies`, `litNo_copies` | proved |
| Theorem B | `fw_gap_np_hard_ge_proof`, `Lits.gap_of_no`, `Lits.polyTime_encFW_fwInst` | proved, with `kmin + 1` copies and the clause-free input sent to `(1, 0, kmin)` (routes 9, 10) |

### Section 5

| Written proof | Lean | Status |
|---|---|---|
| Theorem C, the map | `Channel.mainInst`, `Channel.idPair` and the parameters of `Channel/Params.lean` | replaced: `τ = 1/(C₁₃ T)` with `T = (81N² + 1) y N⁴ (⌈C₆⌉ + 1)`, `y = 144M + 1`, and the clause-free input sent to the identity pair (route 9) |
| Step 3, the rational `α'` | `exists_alphaApprox` | replaced: route 3 |
| Step 5, integer square roots | `Channel.polyTime_sqrt`, `Channel.invSqrtApprox_spec` | proved: `0 < g` and `1 - ν ≤ c g² ≤ 1` for `c > 0`, `0 < ν ≤ 1` |
| Polynomial time and bit length | `Channel.polyTime_invSqrtApprox`, `Channel.polyTime_encDOCPair_mainInst` | replaced. Both passes use `Channel.zOf`, the numerator of `2(c + 1)/ν` for each positive input `c` and positive `ν`. Lean proves polynomial time for the binary output directly. It does not require common denominators or the separate `O(log M)` bounds for the filters |
| The output is the pair of Lemma 3.4 | `Channel.first_eq`, `Channel.second_eq` | proved |
| Properties, YES and NO | `Channel.encodingProps_T`, `Channel.mainInst_props` | proved |
| Theorem C | `tcp_gap_np_hard` | proved from `HastadE3SAT` and a seed |

### Section 6 and the appendices

| Written proof | Lean | Status |
|---|---|---|
| [LPS] | `exists_baseGraph` | replaced: the theorem is neither proved nor assumed (`LPSRamanujan` records only a restricted consequence, omitting connectedness and simplicity of the eigenvalue `p + 1`). The seed needs only the properties of the base graph in route 6, and `exists_baseGraph` proves them for another graph |
| [H] | the hypothesis `HastadE3SAT` | assumed for `0 < ε < 1/8`, used at `ε = 1/16` |
| Carathéodory's theorem for cones | `ConeFacts.exists_few_of_sum`, from Mathlib's `eq_pos_convex_span_of_mem_convexHull` | replaced: in a finite-dimensional real space `E`, let the admissible atoms be closed under positive rescaling and let some linear functional be positive on every nonzero one; then a finite sum of admissible atoms is a sum of at most `dim E + 1` of them. The atoms of Lemmas 1.1(b) and 1.4(c) satisfy this, and one more atom does no harm |
| Separation; Dirichlet's theorem and quadratic reciprocity | see Sections 1 and 2 above | proved |
| Gershgorin's theorem; the Tarski–Seidenberg theorem | — | not needed (routes 6 and 3) |
| Appendix A | — | the script runs are outside Lean. The prime and size bounds are proved independently in `BaseGraph.Size` |
| Lemma B.1 | `Gap.lemmaB1a`, `Gap.lemmaB1b`, `Gap.lemmaB1b_eq`, `Gap.lemmaB1c`, `Gap.lemmaB1c_psd`, `Gap.lemmaB1d`, `Gap.mu_attained` | replaced in the per-slot layout. For `0 ∉ S`, the quadratic form is nonnegative on vectors supported on `S`. For `0 ∈ S`, Lean gives the criterion `μ(S) ≥ 1/81`, equality of the infima in (b) and attainment of `μ(S)`. For supports containing `0`, `μ` decreases weakly under inclusion and is at least `2/3` if a pair is missed. These facts reduce the test to critical supports |
| Appendix B, scaling | `Gap.gamma_attained`, `Gap.least_scaled`, `Gap.mu_eq_gamma`, `Gap.psd_iff_gamma` | proved. Projection onto the restricted range gives a minimizer at scale one. Completing the square gives `μ(S) = Γ(S)/(1 + Γ(S))` and the equivalent threshold `Γ(S) ≥ 1/80` for positivity on `S` when `0 ∈ S` |
| Appendix B, signs of the copies | `Gap.critical_masks`, `Gap.classified_card`, `Gap.residual_split`, `Gap.best_sign_le`, `Gap.best_sign_exists` | proved in the per-slot layout. For fixed completed pairs, included clause coordinates and vector, each remaining pair can choose the cheaper sign independently |
| Lemma B.2 | `Gap.lemmaB2_le`, `Gap.lemmaB2_ge`, `Gap.zero_budget_min` | proved in the per-slot layout. At zero extra coordinates the minimum over critical supports and the minima of the copy and reduced objectives agree and are attained |
| Appendix B, normal equations | `Gap.Normal.active_range`, `Gap.Normal.bilinear`, `Gap.Normal.expand`, `Gap.Normal.complete`, `Gap.Normal.active_pos`, `Gap.Normal.active_min` | replaced. Slot rows repeat with multiplicity and the quadratic is restricted to the active labels. At zero budget these rows detect every nonzero vector, giving a positive definite normal matrix and the minimum `const − bᵀ A⁻¹ b` for each sign and shift choice. Completion of the square replaces the strict convexity argument |
| Appendix B, grouping and evaluation | `Gap.Normal.group_clauses`, `Gap.Normal.inverse_min`, `Gap.Normal.one_deletion_pos` | replaced. For each distinct clause row only the multiset of shifts contributes. For retained rows with invertible normal matrix Lean gives the inverse formula over the reals. With at most one deletion the matrix on the active labels is positive definite, since a deleted slot still occurs in a retained clause. The integer implementation and the reported runs are outside this argument |
| §0 and Appendix B, exhaustive enumeration | `Gap.deletion_count`, `Gap.reduced_le`, `Gap.reduced_ge`, `Gap.reduced_anti`, `Gap.support_to_trial`, `Gap.trial_to_support`, `Gap.enumeration_min`, `Gap.enumeration_iff`, `Gap.floor_budget` | proved for `0 ≤ E ≤ 4M`, including the floor budget and `E = 1` at `M = 22`. A completed private pair frees its clause. Redundant extras can be spent on unused slot pairs without increasing the objective. The minimum over critical supports equals the attained minimum with exactly `E` slot or clause deletions. Testing all reduced values against `1/80` is equivalent to positivity on every support of size at most `12M + 1 + E` |

## Linear growth (`sources/linear-growth.md`)

| Written step | Lean | Status |
|---|---|---|
| fw(J_k) = k | `Growth.fw_allOnes` | proved, also for `k = 0` |
| A real DOC triple of order `d` in the symmetric convention whose map is entanglement breaking is a finite sum of atoms of width at most `d` | `Growth.inTCP_of_isEntanglementBreaking`, `Growth.tcpWidth_le_of_isEntanglementBreaking` | proved; one direction of Proposition 2.10 of Gulati, Nechita and Park, *Factor widths and compositions of DOC maps*, arXiv:2612.34631v1 |
| The composite triple is in the symmetric convention | `Growth.isRealDOC_comp` | proved |
| The direct sum of a triple in the symmetric convention with an identity block is in this convention; its map is PPT if that of the triple is, and a PPT channel if that of the triple is | `Growth.padTriple_isRealDOC`, `Growth.padTriple_isPPT`, `Growth.padTriple_isChannel` | proved |
| The composition of the extended triples is the extended composite triple | `Growth.padTriple_comp` | proved |
| The extended triple is a sum of atoms, and its composition is entanglement breaking | `Growth.inTCP_padTriple`, `Growth.padTriple_comp_isEntanglementBreaking` | proved |
| Restriction to the first coordinates | `Growth.inTCP_of_padTriple`, `Growth.tcpWidth_le_padTriple` | proved |
| W(d) exists and W(d) ≤ d | `Growth.exists_isGreatest_compWidths` | proved, for every `d`, `d = 0` included |
| The corollary | `Growth.growth_of_encoding`, `linear_growth` | proved |

## Polynomial time

Mathlib has `Turing.TM2ComputableInPolyTime` but no calculus for composing such machines. The
package uses a calculus of polynomial-time programs on binary trees (`Stack.lean`, `Tree.lean`,
`Feasible.lean`, `Arith.lean`, `Codec.lean`). `PolyTime.computable` turns a polynomial-time
program into a Mathlib machine, and `polyTime_of_computable` (`Simulate.lean`) turns the machine of
Håstad's reduction back into a program, so that the reductions can be composed.
