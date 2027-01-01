# Target statement

## Definitions

- **Factor width.** For k ≥ 1, FW_k is the cone of finite sums of matrices
  vv* with at most k nonzero coordinates in each v; FW_0 = {0}. For a
  positive semidefinite (PSD) matrix X, fw(X) is the least k with
  X ∈ FW_k (fw(0) = 0). For real X, real vectors v suffice (separate real
  and imaginary parts).
- **DOC maps.** For d × d real matrices A, B, C with a common diagonal,
  DOC(A, B, C) is the linear map on M_d(C) sending E_ii to diag(A[:, i])
  and, for i ≠ j, E_ij to B_ij E_ij + C_ji E_ji. A is the population matrix
  and B, C are the coherence matrices.
- **PPT, real symmetric coherence convention.** B and C are real symmetric.
  PPT means A is entrywise nonnegative, B and C are PSD, and
  A_ij A_ji ≥ max{B_ij², C_ij²} for all i ≠ j. Trace preservation (being a
  channel) means A is column stochastic.
- **Strict PPT.** The Choi matrix Σ_ij E_ij ⊗ Φ(E_ij) and its partial
  transpose are both positive definite.
- **Atoms, TCP, entanglement breaking.** For x, y ∈ C^d, the atom is the
  triple (|x|²(|y|²)ᵀ, zz*, ww*) with z_i = x_i y_i and
  w_i = x_i conj(y_i). A DOC map is entanglement breaking if and only if its
  triple is a finite sum of atoms.
- **TCP width.** The minimum, over such decompositions, of the maximum of
  |supp(x) ∪ supp(y)| over the atoms used (taking the maximum over the
  empty decomposition to be 0, or equivalently minimizing over nonempty
  decompositions).
- **Composition.** For factors (A, B, B) and (D, E, E), with the first
  applied last, the product DOC(A,B,B) ∘ DOC(D,E,E) has population AD, and
  both product coherences have diagonal diag(AD) and off-diagonal entries
  2B_ij E_ij.
- **Distances** between matrices are Frobenius distances.
- **NP-hard promise distinction.** A polynomial-time transformation sends
  every yes-instance of an NP-hard promise problem to the first case and
  every no-instance to the second case (a polynomial-time many-one
  reduction).

## Claim

There is an absolute integer m ≥ 3 with the following properties.

1. **Encoding.** For every integer n ≥ 1 and every real PSD n × n matrix X,
   there exist two real PPT DOC quantum channels Φ₁, Φ₂ on M_{2mn}(C) with
   all of the following properties:
   - both have positive definite Choi matrices and positive definite
     partially transposed Choi matrices;
   - the composition Φ₁ ∘ Φ₂ is entanglement breaking;
   - both coherence matrices of the composition Φ₁ ∘ Φ₂ have ordinary PSD
     factor width at most m;
   - the TCP width w of Φ₁ ∘ Φ₂ satisfies fw(X) ≤ w ≤ max{m, fw(X)}.

   In particular w = fw(X) whenever fw(X) ≥ m.
2. **Hardness for channels.** Given two rational real PPT DOC channels and
   an integer k, it is NP-hard under polynomial-time many-one reductions to
   distinguish TCP width at most k from TCP width greater than (1 + 1/256)k
   for their composition. This holds even under the simultaneous promises
   that both channels are strictly PPT, their composition is entanglement
   breaking, both coherence matrices of the composition have ordinary
   factor width at most m, and k ≥ m. The input size is the binary encoding
   length of the two triples and of k.
3. **Hardness for matrices.** The same hardness assertion holds for
   ordinary factor width of rational real PSD matrices: given such a matrix
   X and an integer k, it is NP-hard under polynomial-time many-one
   reductions to distinguish fw(X) ≤ k from fw(X) > (1 + 1/256)k.

**Reading.** "Whose two coherence matrices" in item 1 is read as the two
coherence matrices of the composition Φ₁ ∘ Φ₂, as in item 2. The same
integer m serves in all three items.
