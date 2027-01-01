# Linear growth of the TCP width

This file adds one corollary of Theorem A to the statement in `target.md`. The companion paper states
it as its corollary on linear growth. Notation is that of `proof.md`. For d ≥ 1 let W(d) be the largest TCP width of an
entanglement-breaking composition of two PPT DOC maps on M_d(C), given by real triples in the
symmetric convention. The maps need not preserve the trace.

**Corollary (linear growth).** Let m be as in Theorem A.

1. For every k ≥ m there are two strictly PPT DOC channels on M_{2mk}(C) whose composition is
   entanglement breaking and has TCP width exactly k, while its coherence matrices have factor width
   at most m.
2. For all d ≥ 1 we have W(d) ≤ d, and for all d ≥ 2m² we have ⌊d/(2m)⌋ ≤ W(d).

*Proof.*

*The all-ones matrix.* Let J_k be the all-ones matrix of order k ≥ 1 and J_k = Σ v vᵀ with real vectors v.
For all i, j we have Σ (v_i − v_j)² = 1 − 2 + 1 = 0, so every v is constant. A nonzero v has k
nonzero coordinates, hence fw(J_k) = k. Theorem A with X = J_k gives (1).

*Upper bound.* Let T = (A, B, C) be a real triple of order d in the symmetric convention whose map is
entanglement breaking. So its Choi matrix is Σ (u_s ⊗ v_s)(u_s ⊗ v_s)*. Its entries at
((j,i),(j,i)), at ((i,i),(j,j)) and at ((j,i),(i,j)), for i ≠ j in the last two cases, are A_ij, B_ij
and C_ij. The diagonals of B and C are that of A. Hence T is the sum of the atoms a(v_s, u_s). This is
one direction of a known equivalence (A. Gulati, I. Nechita and S.-J. Park, *Factor widths and
compositions of DOC maps*, arXiv:2612.34631v1, Proposition 2.10). An atom of order d has width at most d. The triple of a composition of two such maps is again
in the symmetric convention, so W(d) ≤ d. The set of these widths is not empty, because the zero
map has width 0, and so it has a largest element.

*Lower bound.* Let k = ⌊d/(2m)⌋, so k ≥ m. Take the two channels of (1) on M_{2mk}(C), and replace
each matrix M of their triples by M ⊕ I of order d. By Lemma 1.2 the maps are still PPT and preserve the
trace. The composition rule for real triples shows that the triple of the composition is extended in the
same way. It is a sum of atoms: extend the atoms of the original triple by zero and add the atoms
a(e_i, e_i) for the added coordinates. So the composition is entanglement breaking. If the vectors of
any decomposition of the extended triple are restricted to the first 2mk coordinates, they decompose
the original triple, and no support grows. So the width is at least k. ∎
