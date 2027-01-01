# Factor width inside compositions of two PPT DOC channels: an exact encoding and constant-gap NP-hardness

> This package omits the external script described here.

## 0. Statement and reading

**Theorem.** There is an absolute integer m ≥ 3 with the following
properties.

(A) For every integer n ≥ 1 and every real positive semidefinite n × n
matrix X there are two real PPT diagonal-orthogonal covariant (DOC) quantum
channels Φ₁, Φ₂ on M_{2mn}(C), both with positive definite Choi matrix and
positive definite partially transposed Choi matrix, such that Φ₁ ∘ Φ₂ is
entanglement breaking, both coherence matrices of Φ₁ ∘ Φ₂ have factor
width at most m, and the TCP width w of Φ₁ ∘ Φ₂ satisfies
fw(X) ≤ w ≤ max{m, fw(X)}. In particular w = fw(X) whenever fw(X) ≥ m.

(B) Given a rational real PSD matrix X and an integer k, it is NP-hard under
polynomial-time many-one reductions to distinguish fw(X) ≤ k from
fw(X) > (1 + 1/256)k, also under the promise k ≥ m.

(C) Given two rational real PPT DOC channels and an integer k, it is NP-hard
under polynomial-time many-one reductions to distinguish TCP width at most k
from TCP width greater than (1 + 1/256)k for their composition, even under
the simultaneous promises that both channels are strictly PPT, their
composition is entanglement breaking, both coherence matrices of the
composition have factor width at most m, and k ≥ m. The input size is the
binary length of the two triples and of k.

*Reading.* "Whose two coherence matrices" in the statement is read as the two
coherence matrices of the composition, as in its second half. The proof also
gives factor width at most m for the coherence matrices of each factor
(Lemma 3.2(a), Lemma 3.4(c)). The order of composition is the one fixed in
the statement: for factors (A, B, B) and (D, E, E), with the first applied
last, the product population is AD.

The integer m is the size of the fixed seed of Section 2. Results quoted
without proof are listed in Section 6. There are two: the Ramanujan graphs
of Lubotzky, Phillips and Sarnak, and Håstad's theorem on E3-SAT. Appendix
A lists the finite checks run by the external script. Appendix B proves the
reduction that makes its check of the gap lemma complete.

**What the proof establishes and what it leaves open.** All three parts are
proved. The integer m lies between 2.52 × 10^{735} and 2.71 × 10^{735} (for the
least prime q > 17^{198} with q ≡ 1 (mod 68); taking the explicit prime
q₀ = 17 · 19657 · 2^{791} + 1 gives h = 2428 and m ≈ 2.70 × 10^{735}) and
is not computed. The reduction of
part (C) is a fixed polynomial-time algorithm. Its fixed data are the
rational seed data of Section 2, the minimal polynomial and a rational
isolating interval of the real algebraic number α, a coordinate p
(Lemma 2.8), and finitely many rational bounds for seed constants. They are
shown to exist but are not computed. The real matrix W of Lemma 2.8 is not
part of these data: the algorithm depends on W only through p and the
bounds. This is the usual meaning of "there is a
polynomial-time many-one reduction", and it is how the hardness is claimed.

## 1. Definitions and basic facts

Vectors are columns. e_i is a coordinate vector, J an all-ones matrix,
supp(v) the set of nonzero coordinates of v, and ⊙ the entrywise product.
|v|² is the vector of squared moduli, M[S] the principal submatrix on S,
dg(N) the diagonal part of N, and ‖·‖_F the Frobenius norm. M ⪰ 0 means
positive semidefinite (PSD) and M ≻ 0 positive definite.

### 1.1 Factor width

For an integer k ≥ 1, FW_k is the set of real symmetric matrices that are
finite sums of vvᵀ with v real and |supp(v)| ≤ k; FW_0 = {0}. Throughout
this proof, factor-width levels k are nonnegative integers (for any real
k ≥ 0, |supp(v)| ≤ k is equivalent to |supp(v)| ≤ ⌊k⌋). For real PSD X,
fw(X) is the least integer k ≥ 0 with X ∈ FW_k (it exists: every PSD
n × n matrix is in FW_n). fw does not change under multiplication by a
positive number or under congruence by an invertible diagonal matrix.

**Lemma 1.1.** Let k ≥ 0 be an integer. (a) If G = Σ b b* with complex b,
|supp(b)| ≤ k, then Re G ∈ FW_k. In particular a real matrix of that form
is in FW_k.
(b) FW_k is a closed convex cone.
(c) If T is real symmetric and vᵀTv ≥ 0 for every real v with
|supp(v)| ≤ k, then v*Tv ≥ 0 for every such complex v, and Tr(TZ) ≥ 0 for
every Z ∈ FW_k.

*Proof.* (a) For b = u + iv with u, v real, Re(bb*) = uuᵀ + vvᵀ, and
supp(u), supp(v) ⊆ supp(b). (b) Since k ≥ 0 is an integer, min(k, n) is an
integer in {0, …, n}, and FW_k = Σ_S PSD_S, a finite sum over sets S of
size min(k, n), where PSD_S is the closed cone of PSD matrices vanishing
outside S × S (for k = 0 the sole set is S = ∅ with PSD_∅ = {0}; for
k ≥ 1 every matrix in PSD_S is a sum of vvᵀ with supp v ⊆ S by its spectral
decomposition). Convexity is clear. If Z^(r) = Σ_S Z_S^(r) → Z, then
0 ⪯ Z_S^(r) and Tr Z_S^(r) ≤ Tr Z^(r) is bounded. Along a subsequence every
Z_S^(r) converges to some Z_S ∈ PSD_S, and Z = Σ_S Z_S. (c) For
v = u + iw, v*Tv = uᵀTu + wᵀTw, and Tr(T vvᵀ) = vᵀTv. ∎

### 1.2 DOC triples and maps; PPT

A real DOC triple of order d is (A, B, C), with A a real d × d matrix and B,
C real symmetric, all three with the same diagonal. The DOC map
Φ = Φ_{A,B,C} on M_d(C) is the linear map with

  Φ(e_i e_iᵀ) = diag(A[:, i]),  Φ(e_i e_jᵀ) = B_ij e_i e_jᵀ + C_ji e_j e_iᵀ (i ≠ j).

The Choi matrix is J(Φ) = Σ_{i,j} e_i e_jᵀ ⊗ Φ(e_i e_jᵀ), and the partial
transpose transposes the second tensor factor. Φ is PPT if J(Φ) and its
partial transpose are PSD, and strictly PPT if both are positive definite.
It is a channel if, in addition, it preserves the trace.

**Lemma 1.2.** For a real DOC triple (A, B, C) and a real c ≥ 0:
(a) J(Φ) ⪰ cI if and only if B ⪰ cI and, for every pair i < j, the 2 × 2
matrix [[A_ji, C_ji], [C_ij, A_ij]] is ⪰ cI. The partial transpose of
J(Φ_{A,B,C}) is J(Φ_{A,C,B}).
(b) With c = 0: Φ is PPT if and only if A ≥ 0 entrywise, B ⪰ 0, C ⪰ 0 and
A_ij A_ji ≥ max{B_ij², C_ij²} for i ≠ j.
(c) Φ preserves the trace if and only if every column of A sums to 1.

*Proof.* In the basis e_i ⊗ e_k the only nonzero entries of J(Φ) are
J[(i,k),(i,k)] = A_ki, J[(i,i),(j,j)] = B_ij and J[(i,j),(j,i)] = C_ji
(i ≠ j). So J(Φ) is the direct sum of B on span{e_i ⊗ e_i} and, for each
pair i < j, of the 2 × 2 matrix [[A_ji, C_ji], [C_ij, A_ij]] on
span{e_i ⊗ e_j, e_j ⊗ e_i}. This gives the first claim of (a). The partial
transpose sends the entry at ((i,k),(j,l)) to ((i,l),(j,k)). It fixes the
population entries and exchanges the positions of B_ij and C_ji. Since B
and C are symmetric, the result is J(Φ_{A,C,B}). (b) A 2 × 2 real
symmetric matrix is PSD if and only if its diagonal entries are nonnegative
and its determinant is nonnegative. The diagonal entries A_ii appear inside
B ⪰ 0. (c) Tr Φ(e_i e_iᵀ) is the i-th column sum of A, and
Tr Φ(e_i e_jᵀ) = 0 for i ≠ j. ∎

The completely depolarizing channel Δ(Y) = Tr(Y) I/d is the DOC map with
triple (J/d, I/d, I/d). Its Choi matrix and its partial transpose are both
I/d. Mixing maps mixes their triples, because the map Φ ↦ (A, B, C) is
linear.

**Lemma 1.3 (composition).** For real triples with symmetric coherences,
Φ_{A,B,B} ∘ Φ_{D,E,E} = Φ_{P,V,V} with P = AD, V_ii = P_ii and
V_ij = 2B_ij E_ij for i ≠ j.

*Proof.* Φ_{D,E,E}(e_j e_jᵀ) = Σ_k D_kj e_k e_kᵀ, whose image under
Φ_{A,B,B} is Σ_k D_kj diag(A[:, k]) = diag((AD)[:, j]). For i ≠ j, put
β = B_ij = B_ji and η = E_ij = E_ji. Then Φ_{D,E,E}(e_i e_jᵀ) =
η(e_i e_jᵀ + e_j e_iᵀ), and Φ_{A,B,B}(e_i e_jᵀ + e_j e_iᵀ) =
2β(e_i e_jᵀ + e_j e_iᵀ). ∎

### 1.3 Atoms, TCP width, entanglement breaking

For x, y ∈ C^d the atom a(x, y) is the triple

  a(x, y) = ( |x|²(|y|²)ᵀ, zz*, ww* ),  z = x ⊙ y,  w = x ⊙ conj(y).

Its width is |supp(x) ∪ supp(y)|. A triple is TCP if it is a finite sum of
atoms. For an integer k ≥ 0, it is in TCP^k if it is a finite sum of atoms
of width at most k (taking the maximum width over the empty sum to be 0,
or equivalently minimizing over nonempty decompositions using the zero atom
a(0, 0) of width 0). The TCP width of a TCP triple, and of its DOC map, is
the least integer k ≥ 0 for which it lies in TCP^k. A map is entanglement
breaking (EB) if its Choi matrix is separable.

**Lemma 1.4.** (a) A DOC map whose triple is TCP is EB.
(b) If (A, B, C) ∈ TCP^k, then B = Σ zz* with |supp z| ≤ k, and
|x_u|²|y_v|² ≤ A_uv for every atom a(x, y) of the decomposition.
(c) An element of TCP^k of order d is a sum of at most 3d² atoms of width
at most k.
(d) If N ≥ 0 entrywise and d ≥ 2, then (N, dg N, dg N) ∈ TCP².
(e) c·a(x, y) = a(c^{1/2}x, y) for c ≥ 0, so TCP^k is a cone.

*Proof.* (a) Let v = y ⊗ x, and let 𝒯 be the average of conjugation by
D_ε ⊗ D_ε over the 2^d diagonal sign matrices D_ε. The entry of vv* at
((i,k),(j,l)) is y_i x_k conj(y_j x_l). Averaging multiplies it by the mean
of ε_iε_kε_jε_l, which is 1 if the four indices pair up and 0 otherwise.
The surviving entries are |y_i|²|x_k|² at ((i,k),(i,k)), z_i conj(z_j) at
((i,i),(j,j)), and y_i x_j conj(y_j x_i) = w_j conj(w_i) at ((i,j),(j,i)).
By the proof of Lemma 1.2, this is J of the map of a(x, y). So the Choi
matrix of an atom is an average of product matrices
(D_ε y ⊗ D_ε x)(D_ε y ⊗ D_ε x)*. Since the map from triples to Choi
matrices is linear, a TCP triple has a separable Choi matrix.
(b) The coherence of a(x, y) is zz* with supp z ⊆ supp x ∩ supp y. The
population of a sum of atoms is the sum of their populations, all
nonnegative. (c) Atoms lie in the real vector space of all arrays (A, B, C)
with A a real and B, C complex Hermitian d × d matrices. No condition on the
diagonals is imposed on this space, so its dimension is d² + d² + d² = 3d².
(It is larger than the space of real DOC triples of 1.2, where B and C are
real symmetric and the three diagonals agree; atoms with complex x, y need
not lie in that one.) By Carathéodory's theorem for cones and (e),
an element of the cone generated by atoms of width ≤ k is a nonnegative
combination of at most 3d² of them, and hence a sum of at most 3d² atoms.
(d) For i ≠ j, a(N_ij^{1/2} e_i, e_j) = (N_ij e_i e_jᵀ, 0, 0) has width at
most 2 (width 2 if N_ij > 0 and width 1 if N_ij = 0), and
a(N_ii^{1/4} e_i, N_ii^{1/4} e_i) = (N_ii e_i e_iᵀ, N_ii e_i e_iᵀ,
N_ii e_i e_iᵀ) has width at most 1; summing over all i, j gives
(N, dg N, dg N) ∈ TCP². (e) is immediate. ∎

**Lemma 1.5 (diagonal filters).** Let g ∈ R^d have positive entries and
G = diag(g).
(a) Y ↦ Φ_{A,B,C}(GYG) has triple (AG², GBG, GCG), and
Y ↦ GΦ_{A,B,C}(Y)G has triple (G²A, GBG, GCG).
(b) (A, B, C) ↦ (AG², GBG, GCG) sends a(x, y) to a(x, g ⊙ y), of the same
width, and its inverse is the same map with g^{-1}. So it preserves
TCP^k, and GBG ∈ FW_k if and only if B ∈ FW_k.

*Proof.* (a) G e_i e_jᵀ G = g_i g_j e_i e_jᵀ. (b) |x|²(|y|²)ᵀG² =
|x|²(|g ⊙ y|²)ᵀ, and z, w are multiplied entrywise by g. ∎

### 1.4 Difference constraints

**Lemma 1.6.** Let S be a finite set and h_ij integers for i ≠ j in S.
There are integers q_i with q_i − q_j ≥ h_ij for all i ≠ j if and only if
every simple directed cycle i₁ → i₂ → … → i_l → i₁ (l ≥ 2) in S has
h_{i₁i₂} + … + h_{i_l i₁} ≤ 0.

*Proof.* Summing the inequalities around a cycle gives 0 ≥ Σh. Conversely,
let q_i be the largest h-sum σ(π) over simple directed paths π starting at i
(the empty path counts, so q_i ≥ 0). Let i ≠ j, and let π start at j with
σ(π) = q_j. If i ∉ π, then i → j followed by π is a simple path from i, so
q_i ≥ h_ij + q_j. If i ∈ π, split π into π₁ (from j to i) and π₂ (from i
onward). The cycle i → j followed by π₁ is simple, so h_ij + σ(π₁) ≤ 0.
Also σ(π₂) ≤ q_i. Hence q_j = σ(π₁) + σ(π₂) ≤ −h_ij + q_i. ∎

## 2. The seed

The seed is a fixed pair of PPT triples of a fixed order m. Their product
has a coherence matrix V that does not depend on a parameter t. Adding the
least multiple αI of the identity puts V on the boundary of a cone 𝒦, and
𝒦 governs every TCP decomposition of the product for small t. A supporting
functional W of 𝒦 at that boundary point does the extraction in Section 3.

### 2.1 The distance kernel of a forest

For 0 < α < 1 and an integer Δ ≥ 0, put
β(α, Δ) := (1 − α²)/(1 + (Δ − 1)α² + Δα).

**Lemma 2.1.** Let F be a nonempty finite forest with maximum degree at
most Δ, and let 0 < α < 1. Put K_ab = (−α)^{dist_F(a,b)} when a, b lie in
one component, and K_ab = 0 otherwise. Then K ≻ 0 and λ_min(K) ≥ β(α, Δ).
In particular β(4/5, 18) = 1/73.

*Proof.* K is block diagonal over the components, so let F be a tree. Let M
be the symmetric matrix with M_aa = (1 + (deg a − 1)α²)/(1 − α²),
M_ab = α/(1 − α²) for adjacent a, b, and 0 otherwise. Fix a ≠ b, and let
ℓ = dist(a, b) ≥ 1. One neighbour of b is at distance ℓ − 1 from a and the
other deg(b) − 1 neighbours are at distance ℓ + 1, so

  (1 − α²)(KM)_ab = (−α)^ℓ(1 + (deg b − 1)α²) + α[(−α)^{ℓ−1} + (deg b − 1)(−α)^{ℓ+1}]
                  = (−α)^ℓ[1 + (deg b − 1)α² − 1 − (deg b − 1)α²] = 0,

and (1 − α²)(KM)_bb = 1 + (deg b − 1)α² − α² deg b = 1 − α². So KM = I.
Root the tree at r. Then

  (1 − α²)M = (1 − α²) e_r e_rᵀ + Σ_{edges (parent p, child c)} (α e_p + e_c)(α e_p + e_c)ᵀ,

because the right side has entry α on each edge, entry
1 + α²·#children(a) = 1 + (deg a − 1)α² at a ≠ r, and
α² deg r + 1 − α² at r. Hence M ⪰ 0. Being invertible, M ≻ 0, and so is
K = M^{-1}. By Gershgorin's theorem,
λ_max(M) ≤ max_a (M_aa + deg(a)α/(1 − α²)) ≤ 1/β(α, Δ), and
λ_min(K) = 1/λ_max(M). At α = 4/5 and Δ = 18 the denominator is
1 + 17·16/25 + 72/5 = 657/25, and 1 − α² = 9/25, so β = 9/657 = 1/73. ∎

### 2.2 A locally positive witness

**Lemma 2.2.** Let 0 < α < 1, let k ≥ 2 and R ≥ 1 be integers, and let G
be a graph with maximum degree at most Δ and girth larger than kR. Put
H_ij = (−α)^{dist_G(i,j)} if dist_G(i,j) ≤ R, and H_ij = 0 otherwise. Then
H_ii = 1 and H[S] ⪰ (β(α,Δ) − (k − 1)α^{R+1}) I for every vertex set S
with |S| ≤ k. For α = 4/5, Δ = 18, k = 12 and R = 33 this is
H[S] ⪰ I/146.

*Proof.* If S = ∅, then H[S] is the empty 0 × 0 matrix and the bound holds
vacuously (its quadratic form on C^0 is identically zero). Assume now that
|S| = s with 1 ≤ s ≤ k. Join two distinct vertices of S when their
G-distance is at most R, and choose a spanning forest of this auxiliary
graph on S. Since s ≥ 1, it has at most s − 1 edges. Replace each of these
edges by a shortest path of G, and let F be the union of these paths and
the vertices of S. Then F is a nonempty finite subgraph of G with at most
(s − 1)R < kR edges, fewer than the girth, so F is a nonempty finite
forest. Let a, b ∈ S with dist_G(a, b) ≤ R. If a = b, then
dist_F(a, b) = 0 = dist_G(a, b). If a ≠ b, let π be a shortest G-path from
a to b. Then F ∪ π has at most sR ≤ kR edges, so it is a forest too. Since
a and b are distinct and adjacent in the auxiliary graph, they are joined
by a simple path inside F. That path and π are simple paths from a to b in
the forest F ∪ π, so they coincide, and dist_F(a, b) = dist_G(a, b). Let K
be the kernel of Lemma 2.1 on the nonempty finite forest F. Since F has
maximum degree at most Δ, K[S] ⪰ β I. Put Z = H[S] − K[S]; its diagonal is 0. If
dist_G(a,b) ≤ R, then Z_ab = 0. If dist_G(a,b) > R, then H_ab = 0 and K_ab
is 0 or has modulus α^{dist_F(a,b)} ≤ α^{R+1}, because dist_F ≥ dist_G.
Each row of Z has at most s − 1 nonzero entries, each of modulus at most
α^{R+1}, so ‖Z‖ ≤ (k − 1)α^{R+1}. For the constants:
11·(4/5)^{34} < 1/146 (an exact rational comparison), and
1/73 − 1/146 = 1/146. ∎

### 2.3 The base graph

Fix k₀ = 12 and R₀ = 33. Let q be the least prime q > 17^{198} with
q ≡ 1 (mod 68). Such a prime exists and satisfies
q ≤ q₀ := 17 · 19657 · 2^{791} + 1: indeed q₀ > 17^{198},
q₀ ≡ 1 (mod 68), and q₀ is prime by Proth's test, since
17 · 19657 < 2^{791} and 3^{(q₀−1)/2} ≡ −1 (mod q₀) (every prime divisor
r of q₀ has 2^{791} | (r − 1), hence r > 2^{791} > q₀^{1/2}). By the
theorem of Lubotzky, Phillips and Sarnak (Section 6), applied with p = 17
(and 17² < 17^{198} < q), there is a simple 18-regular graph G
on n₀ = q(q² − 1)/2 vertices. Its adjacency matrix S
has every eigenvalue other than 18 of modulus at most 2·17^{1/2} < 9
(since 4·17 < 81), and its girth is at least 2 log₁₇ q > 396 = k₀R₀. Label
its vertices 0, …, n₀ − 1. Put

  B := I + S/9,  H := the matrix of Lemma 2.2 with α = 4/5, k = 12, R = 33.

For real symmetric Z let U(Z) be the matrix with U(Z)_ii = Σ_j |Z_ji| and
U(Z)_ij = 2Z_ij (i ≠ j).

(B1) B ≻ 0, since λ_min(B) ≥ 1 − 2·17^{1/2}/9 > 0.
(B2) H_ii = 1, and H[S] ⪰ I/146 ⪰ 0 whenever |S| ≤ 12.
(B3) Tr(H U(B)) = −n₀/5. Indeed U(B)_ii = 1 + 18/9 = 3, U(B)_ij = 2/9 on
the 18n₀ ordered edges and 0 elsewhere off the diagonal, and H_ij = −4/5 on
edges. So Tr(H U(B)) = 3n₀ − 18n₀(4/5)(2/9) = 3n₀ − 16n₀/5.

### 2.4 The six-track lift

Orient each edge of G arbitrarily as e = (s(e), τ(e)). Let 𝓔 be the set of
the 9n₀ oriented edges, and let h = ⌈log₂ n₀⌉, so that every label has at
most h binary digits. Write bit_j(e) for the j-th binary digit of τ(e),
counted from the least significant (j = 1, …, h).

*Lists.* ℓ₀ lists 𝓔 sorted by source, with ties in a fixed order. For
j = 1, …, h, ℓ_j lists the edges with bit_j = 0 in their ℓ_{j−1} order,
followed by the edges with bit_j = 1 in their ℓ_{j−1} order. By induction,
ℓ_j is sorted by the number formed by the j lowest digits of the target.
In particular ℓ_h is sorted by target.

*Vertices.* The lifted graph Γ has vertex set Ω, consisting of a root r_v
for each vertex v of G, and for each edge e the vertices a_e^j
(j = 1, …, h + 1), b_e^j and c_e^j (j = 1, …, h), and f_e. So
m := |Ω| = n₀ + 9n₀(3h + 2).

*Tracks.* Ω is split into six linearly ordered tracks:
R, the roots in label order;
A, the a_e^j, ordered by j and, for fixed j, in the order of ℓ_{j−1};
B₀ and B₁, where b_e^j lies on B_β with β = bit_j(e), ordered by j and, for
fixed j, in the order of ℓ_{j−1};
C, the c_e^j, ordered by j and, for fixed j, in the order of ℓ_j;
F, the f_e in the order of ℓ_h.

*Edges.* For each e, Γ contains the path

  r_{s(e)} – a_e^1 – b_e^1 – c_e^1 – a_e^2 – … – c_e^h – a_e^{h+1} – f_e – r_{τ(e)},

and no other edges. a_e^{h+1} – f_e is the *weak* edge of e; all other edges
are *strong*.

*Fibres.* π: Ω → V(G) is π(r_v) = v, π(f_e) = τ(e), and π = s(e) on all of
a_e^j, b_e^j, c_e^j. Each fibre of π is connected by strong edges, and no
strong edge joins two fibres. A weak edge joins the fibres of s(e) and τ(e).
N(u) is the set of neighbours of u in Γ and N[u] = N(u) ∪ {u}.

**Lemma 2.3 (order).**
(O1) No edge of Γ joins two vertices of one track.
(O2) If u < v on a track and π(u) ≠ π(v), then u and v have no common
neighbour.
(O3) If u < v on a track X with π(u) ≠ π(v), y ∈ N(u), z ∈ N(v), and y and z
lie on one track Y, then y < z.

*Proof.* (O1) can be read off the paths. The pairs of tracks joined by
edges are {R,A} (r_{s(e)} – a_e^1), {A,B_β} (a_e^j – b_e^j), {B_β,C}
(b_e^j – c_e^j), {C,A} (c_e^j – a_e^{j+1}), {A,F} (a_e^{h+1} – f_e) and
{F,R} (f_e – r_{τ(e)}).

Except for {R,A} and {F,R}, the edges between two tracks form a matching
(each vertex has at most one neighbour on the other track), and the matching
is increasing. Both tracks are ordered first by stage, with stage j of C
matched to stage j + 1 of A. Inside a stage the two matched families are
listed in the same order: ℓ_{j−1} for a^j against b^j; ℓ_j for c^j against
a^{j+1}; ℓ_h for a^{h+1} against f. For b^j with bit_j(e) = β against c^j,
the order is ℓ_{j−1} restricted to bit_j = β against ℓ_j, and these agree
on that set by the definition of ℓ_j. For a matching, a common neighbour of
two distinct vertices of one track cannot exist, so (O2) holds, and (O3) is
the statement that the matching is increasing.

{R, A}. Each a_e^1 has the single root neighbour r_{s(e)}, and A lists the
a_e^1 by source (ℓ₀). Two roots have no common neighbour on A. If
r_v < r_{v′}, their neighbours a_e^1 and a_{e′}^1 satisfy s(e) = v < v′ =
s(e′), so a_e^1 < a_{e′}^1. If a_e^1 < a_{e′}^1 lie in different fibres,
then s(e) ≠ s(e′), so s(e) < s(e′), and their root neighbours are
different and in the same order.

{F, R}. Each f_e has the single root neighbour r_{τ(e)}, and F is sorted by
target. If f_e < f_{e′} lie in different fibres, then τ(e) < τ(e′). If
r_v < r_{v′}, their neighbours f_e and f_{e′} have τ(e) = v < v′ = τ(e′),
so f_e < f_{e′}.

For (O2), a common neighbour of two vertices of one track lies on some
other track. The matching cases and the two cases above exclude it, given
different fibres. ∎

### 2.5 Exponents

For u ≠ z in Ω, call (u, z) *forward* if some v on the track of u has u < v,
π(u) ≠ π(v) and z ∈ N[v].

**Lemma 2.4.** (i) If (u, z) is forward then z ∉ N[u].
(ii) (u, z) and (z, u) are not both forward.

*Proof.* Let (u, z) be forward through v, on the track X of u. (i) If z is
on X, then z ∈ N[v] forces z = v by (O1), and v ∉ N[u] by (O1). Otherwise
z ∈ N(v), z ≠ u, and z ∉ N(u) by (O2). (ii) Let (z, u) be forward through
v′: z < v′ on the track of z, π(z) ≠ π(v′), and u ∈ N[v′]. If z is on X,
then z = v as before, and v′ is on X with u ∈ N[v′], so u = v′. This gives
v = z < v′ = u < v, which is impossible. Otherwise z ∈ N(v) lies on a track
Y ≠ X, v′ lies on Y, and u ∈ N(v′). Apply (O3) to u < v on X, with
v′ ∈ N(u) and z ∈ N(v) on Y. It gives v′ < z, contradicting z < v′. ∎

Put a_uz = 1 if (u, z) is forward, a_uz = −1 if (z, u) is forward, and
a_uz = 0 otherwise (including u = z). This is well defined,
a_uz = −a_zu, and a_uz = 0 for z ∈ N[u].

### 2.6 The two seed triples

Let σ > 0 be rational. Define the real symmetric matrix E on Ω as the sum
of three parts: 1 on the diagonal at every root (B_vv = 1); 1/9 at the two
off-diagonal positions of every weak edge (B_{s(e)τ(e)} = 1/9); and σ times
the Laplacian Λ of the strong edges. Put D := |E| entrywise. Every vertex
is an end of a strong edge, so E_uu > 0, and E_uz ≠ 0 exactly when
z ∈ N[u].

**Lemma 2.5.** For all sufficiently large σ, E ≻ 0. For such σ, every
t ∈ (0, 1) and every δ ∈ (0, 1), with A(t) := (t^{a_uz})_{u,z} and
L := (1 − δ)J + δI, the triples (A(t), L, L) and (D, E, E) are PPT, and
λ_min(L) = δ.

*Proof.* Write E = R₀ + σΛ. Λ ⪰ 0, and its kernel 𝒩 consists of the vectors
constant on fibres. For x = c ∘ π ∈ 𝒩,
xᵀR₀x = Σ_v c_v² + Σ_e (2/9) c_{s(e)} c_{τ(e)} = cᵀBc ≥ λ_min(B)|c|²
≥ λ₁|x|², where λ₁ := λ_min(B)/(largest fibre size) > 0 by (B1). Let μ be
the least positive eigenvalue of Λ and ρ₀ := ‖R₀‖. For x ∈ 𝒩 and w ⊥ 𝒩,
since Λx = 0,

  (x + w)ᵀE(x + w) ≥ λ₁|x|² − 2ρ₀|x||w| + (σμ − ρ₀)|w|²,

which is positive for (x, w) ≠ 0 once (σμ − ρ₀)λ₁ > ρ₀². The triple
(D, E, E) has D ≥ 0, common diagonal E_uu, E ≻ 0 and D_uz D_zu = E_uz². The
triple (A(t), L, L) has A(t) > 0, common diagonal 1, L ⪰ δI with equality on
vectors of sum zero, and for all u ≠ z, A_uz A_zu = 1 ≥ (1 − δ)² = L_uz².
Apply Lemma 1.2(b). ∎

Fix such a rational σ. By Lemma 1.3, Φ_{A(t),L,L} ∘ Φ_{D,E,E} has
population P(t) = A(t)D, with

  P_uv(t) = Σ_{z ∈ N[v]} t^{a_uz} D_zv,

and both coherences equal to V = V_δ. Because a_uz = 0 for z ∈ N[u], V is
given by

  V_uu = P_uu(t) = Σ_z D_zu =: col_u,  V_uv = 2(1 − δ)E_uv (u ≠ v).

So V does not depend on t, and V = (1 − δ)U(E) + δ dg U(E). Moreover

  U(E) = E + Σ_{u<v} |E_uv| (e_u + sgn(E_uv) e_v)(e_u + sgn(E_uv) e_v)ᵀ ⪰ E,

so V ⪰ (1 − δ)U(E) + δ dg(U(E)) ≻ 0 (dg U(E) ≻ 0).

### 2.7 Admissible sets

For u, v ∈ Ω put h_uv := min{a_uz : z ∈ N[v]} and
coef_uv := Σ{D_zv : z ∈ N[v], a_uz = h_uv} > 0.

**Lemma 2.6.** For u ≠ v in Ω and t ∈ (0, 1):
(a) coef_uv t^{h_uv} ≤ P_uv(t) ≤ col_v t^{h_uv};
(b) h_uv ∈ {−1, 0, 1}, h_uv ≤ a_uv, h_uv + h_vu ≤ 0, and h_uv ≤ 0 if
D_uv ≠ 0;
(c) if u < v on a track and π(u) ≠ π(v), then h_uv = 1;
(d) if u < v < w on a track, π(u) ≠ π(v) and π(v) ≠ π(w), then
h_uv + h_vw + h_wu ≥ 1.

*Proof.* (a) P_uv(t) is a sum of terms D_zv t^{a_uz} with a_uz ≥ h_uv and
0 < t < 1. The terms with a_uz = h_uv sum to coef_uv t^{h_uv}. (b) Taking
z = v gives h_uv ≤ a_uv, so h_uv + h_vu ≤ a_uv + a_vu = 0. If D_uv ≠ 0, then
u ∈ N[v] and a_uu = 0. (c) Every z ∈ N[v] has z ≠ u (as u ∉ N[v] by (O1)),
and (u, z) is forward through v. (d) By (c), together with h_wu ≥ −1. ∎

A set S ⊆ Ω is *admissible* if there are integers q_u (u ∈ S) with
q_u − q_v ≥ h_uv for all u ≠ v in S. Subsets of admissible sets are
admissible. By Lemma 1.6, S is admissible if and only if no simple directed
cycle in S has positive h-sum. By Lemma 2.6(b), every set of at most two
elements is admissible.

**Lemma 2.7.** An admissible set meets at most two fibres of π on each
track, hence at most 12 fibres in all.

*Proof.* List the elements of S on one track in increasing order, and look
at their π-values. Suppose the value changes at two places. Take u in the
first run, v in the second and w the first element of the third. Then
u < v < w, π(u) ≠ π(v) and π(v) ≠ π(w). By Lemma 2.6(d) the cycle
u → v → w → u has positive sum, so S is not admissible. ∎

### 2.8 The cone, the boundary point and its supporting functional

Let 𝒦 be the set of finite sums of real PSD matrices on Ω, each vanishing
outside S × S for some admissible S. As in Lemma 1.1(b), 𝒦 is a closed
convex cone. It contains every PSD matrix supported on one or two
coordinates. In particular Z + aI ∈ 𝒦 for every real symmetric Z and every
a ≥ max_u (Σ_{v≠u}|Z_uv| − Z_uu): write Z + aI as
Σ_{u<v} |Z_uv|(e_u + sgn(Z_uv)e_v)(e_u + sgn(Z_uv)e_v)ᵀ plus the
nonnegative diagonal matrix with entries Z_uu + a − Σ_{v≠u}|Z_uv| (when Z
has nonnegative diagonal, a ≥ max_u Σ_{v≠u}|Z_uv| suffices).

Put H̃_uv := H_{π(u)π(v)}. Let S be admissible and z supported on S. Then
z*H̃z = c*H[π(S)]c with c_i = Σ_{π(u)=i} z_u, and |π(S)| ≤ 12 by Lemma 2.7.
By (B2), z*H̃z ≥ 0, so Tr(H̃Z) ≥ 0 for all Z ∈ 𝒦.

Let N_s be the number of strong edges. Each strong edge lies inside one
fibre, where H̃ = 1. Each weak edge joins the fibres of the two ends of an
edge of G, where H̃ = −4/5. Hence

  Σ_u col_u = (n₀ + 2σN_s) + (2σN_s + 2n₀) = 3n₀ + 4σN_s,
  Σ_{u≠v} H̃_uv · 2E_uv = 2N_s·(1)(−2σ) + 18n₀·(−4/5)(2/9) = −4σN_s − 16n₀/5,

and therefore

  Tr(H̃V_δ) = Σ_u col_u + (1 − δ)Σ_{u≠v} H̃_uv 2E_uv = −n₀/5 + δ(4σN_s + 16n₀/5).

(Equivalently Tr(H̃V_δ) = Tr(H U(B)) + δ(4σN_s − (4/9)Σ_e H_{s(e)τ(e)}),
an identity that holds for every graph and every symmetric H with H_vv = 1.
The external script checks it exactly on small lifts.)

**Fix** a rational δ ∈ (0, 1) with δ(4σN_s + 16n₀/5) ≤ n₀/10. Then
Tr(H̃V) ≤ −n₀/10 < 0, so V ∉ 𝒦.

**Lemma 2.8 (boundary pair).** Let α := min{a ≥ 0 : V + aI ∈ 𝒦}, and put
Q := V + αI. Then α > 0 is a real algebraic number, Q ≻ 0, Q ∈ 𝒦, and there
are a real symmetric matrix W on Ω and a coordinate p ∈ Ω such that:
(W1) z*Wz ≥ 0 for every complex z with admissible support;
(W2) Tr(WQ) = 0;
(W3) W_pp = 1 and W_uu ≥ 0 for all u;
(W4) |(Wz)_p|² ≤ z*Wz for every complex z such that supp(z) ∪ {p} is
admissible.

*Proof.* The set 𝒜 := {a ≥ 0 : V + aI ∈ 𝒦} is closed because 𝒦 is closed.
It is upward closed because I ∈ 𝒦, it contains all large a by the remark
above, and it does not contain 0. So α exists and α > 0. Q ∈ 𝒦, and
Q ≻ 0 because V ≻ 0. 𝒜 is defined by a first-order formula over the real
field with rational coefficients: membership in 𝒦 asks for finitely many
real matrices Z_S, indexed by the admissible sets S, each PSD and
supported on S × S, with sum V + aI. By the Tarski–Seidenberg theorem, 𝒜 is
a finite union of intervals with real algebraic endpoints, so α is
algebraic.

For r ≥ 1, Q − I/r = V + (α − 1/r)I is not in 𝒦. For α − 1/r ≥ 0 this is
minimality. For α − 1/r < 0, membership would give V = (Q − I/r) +
(1/r − α)I ∈ 𝒦. By separation from a closed convex cone, there is a real
symmetric W_r with ‖W_r‖_F = 1, Tr(W_r Z) ≥ 0 on 𝒦 and
Tr(W_r(Q − I/r)) < 0. A limit point W₀ of the W_r has norm 1,
Tr(W₀Z) ≥ 0 on 𝒦 and Tr(W₀Q) ≤ 0. Since Q ∈ 𝒦, Tr(W₀Q) = 0. For real z
with admissible support, zzᵀ ∈ 𝒦, so zᵀW₀z ≥ 0. For complex z = x + iy,
supp x and supp y lie in supp z, and z*W₀z = xᵀW₀x + yᵀW₀y ≥ 0. Singletons
and pairs are admissible, so W₀ has nonnegative diagonal and PSD 2 × 2
principal submatrices. If its diagonal were zero, W₀ would be zero, so some
(W₀)_pp > 0. Put W := W₀/(W₀)_pp. Then (W1) to (W3) hold. For (W4), let
S′ = supp(z) ∪ {p}. W[S′] ⪰ 0 by (W1), and both e_p and z are supported on
S′. The Cauchy–Schwarz inequality for the PSD form W[S′] gives
|e_pᵀWz|² ≤ (e_pᵀWe_p)(z*Wz) = z*Wz. ∎

### 2.9 The fixed data and its size

From here on the following are fixed: Ω with |Ω| = m, identified with
{1, …, m}; the exponents a_uz and h_uv; the rational matrices E ≻ 0,
D = |E| and V ≻ 0; the rational numbers σ and δ; the algebraic α > 0;
Q = V + αI; W and p. A *seed constant* is a positive number depending only
on these. In particular

  c_E := λ_min(E),  c_V := λ_min(V),  col_max := max_u col_u,
  D_max := max_{u,v} D_uv,  c_min := min_{u≠v} coef_uv,
  q_max := max_u V_uu + α + 1,  C_W := max{1, Σ_{u,v}|W_uv|}.

*Size.* Lemma 2.2 with k = 12 needs R = 33 and girth above 396, and with
q the least prime above 17^{198} in 1 (mod 68) we have
17^{198} < q ≤ q₀ = 17 · 19657 · 2^{791} + 1. Hence
3.85 × 10^{730} < n₀ < 4.13 × 10^{730}, h ∈ {2427, 2428}, and
2.52 × 10^{735} < m = n₀(1 + 9(3h + 2)) < 2.71 × 10^{735} (for the
explicit prime q₀ itself, h = 2428 and m ≈ 2.70 × 10^{735}). Only the
existence of a fixed m matters, and m ≥ 3 is clear.

## 3. The exact encoding (Theorem A)

### 3.1 The two unnormalized triples

Two more seed constants: the integer κ := ⌈q_max/c_min⌉, and a rational c₀
with

  0 < c₀ ≤ min{δ/2, c_E/2, 1/2, c_V^{1/2}/2, α^{1/2}}.

**Data.** An integer n ≥ 1; a real PSD n × n matrix X̄ with X̄_aa ≤ 1 for
all a (hence |X̄_ab| ≤ 1); t ∈ (0, 1); α′ ∈ [α, α + 1]. Put

  s := c₀/n,  γ := 2s²,  Q′ := V + α′I = Q + (α′ − α)I.

The order is d = 2mn. There are *main* coordinates (a, i) and *auxiliary*
coordinates (a, i)′, with a ∈ {1, …, n} (the *block*) and i ∈ Ω. In 2 × 2
block form (main, auxiliary), put

  A′ := I_n ⊗ A(t) + s(J_n − I_n) ⊗ e_p e_pᵀ,   L′ := I_n ⊗ L + s(J_n − I_n) ⊗ e_p e_pᵀ,
  D′ := I_n ⊗ D + s(J_n − I_n) ⊗ e_p e_pᵀ,     E′ := I_n ⊗ E + s(X̄ − dg X̄) ⊗ e_p e_pᵀ,
  R := R¹ ⊕ … ⊕ Rⁿ with R^a_ii := α′ + [i = p](γX̄_aa − (n − 1)s²),  R^a_ij := κP_ij(t) (i ≠ j),

  Â := [[A′, I], [0, I]],  L̂ := L′ ⊕ I,  D̂ := [[D′, 0], [R, I]],  Ê := E′ ⊕ I,

with outer triple Ô := (Â, L̂, L̂) and inner triple Î := (D̂, Ê, Ê).
Distinct blocks are joined only through their p coordinates.

**Lemma 3.1.** (a) Ô and Î are real PPT triples, and L̂ ≻ 0, Ê ≻ 0.
(b) Φ_Ô ∘ Φ_Î has the triple T := (P̂, V̂, V̂), with

  P̂ = [[A′D′ + R, I], [R, I]],  V̂ = V_main ⊕ I,  V_main = I_n ⊗ Q′ + γX̄ ⊗ e_p e_pᵀ.

The main block of P̂ has entries:
(i) at ((a,i),(a,j)), i ≠ j: (1 + κ)P_ij(t);
(ii) at ((a,i),(a,i)): Q′_ii + [i = p]γX̄_aa;
(iii) for a ≠ b: s t^{a_ip} at ((a,i),(b,p)) with i ≠ p; s D_pj at
((a,p),(b,j)) with j ≠ p; s(1 + D_pp) + (n − 2)s² at ((a,p),(b,p)); and 0
at all other ((a,i),(b,j)).

*Proof.* (a) ‖J_n − I_n‖ = n − 1 and s(n − 1) < c₀ ≤ δ/2, so
L′ ⪰ (δ/2)I by Lemma 2.5. X̄ − dg X̄ has entries of modulus at most 1, so
its norm is at most n − 1, and E′ ⪰ (c_E − c₀)I ⪰ (c_E/2)I. All entries
of Â and D̂ are nonnegative. For R^a_pp, (n − 1)s² ≤ c₀² ≤ α ≤ α′. The
diagonals agree: A′_uu = L′_uu = 1, D′_uu = E′_uu = E_uu, and 1 at the
auxiliary coordinates. Pair inequalities: for two distinct main coordinates
(a,i) and (a,j) of one block they are those of Lemma 2.5. Between the main
coordinates (a,p) and (b,p) with a ≠ b they read s·s ≥ s² for (Â, L̂), and
s·s ≥ (sX̄_ab)² for (D̂, Ê). For every other pair of distinct coordinates,
and so for every pair with an auxiliary coordinate, also inside one block,
the coherence entries of L̂ and Ê are 0 and the populations are nonnegative,
so the inequality holds. Apply Lemma 1.2(b).

(b) By Lemma 1.3 the population is ÂD̂ = [[A′D′ + R, I], [R, I]]. Since
(J_n − I_n)² = (n − 1)I_n + (n − 2)(J_n − I_n),

  A′D′ = I_n ⊗ P(t) + s(J_n − I_n) ⊗ (A(t)e_p e_pᵀ + e_p e_pᵀ D)
         + s²((n − 1)I_n + (n − 2)(J_n − I_n)) ⊗ e_p e_pᵀ.

A(t)e_p e_pᵀ has the entries t^{a_ip} in column p, e_p e_pᵀD has the
entries D_pj in row p, and a_pp = 0. This gives (iii). In block a, the
diagonal block of A′D′ + R is P(t) + (n − 1)s² e_p e_pᵀ + R^a. Its
off-diagonal entries are (1 + κ)P_ij(t), and its diagonal entries are
col_i + α′ + [i = p]γX̄_aa = Q′_ii + [i = p]γX̄_aa. By Lemma 1.3, the
coherence has the diagonal of P̂ and off-diagonal entries 2L̂_uv Ê_uv.
Between two main coordinates (a,i) and (a,j) with i ≠ j this is
2(1 − δ)E_ij = V_ij = Q′_ij; between the main coordinates (a,p) and (b,p)
with a ≠ b it is 2s·sX̄_ab = γX̄_ab; and for every other pair u ≠ v it is 0.
In particular it is 0 whenever u or v is auxiliary, also for (a,i)′ and
(a,j)′ in one block, because L̂ and Ê have no off-diagonal entries there.
This gives V̂ = V_main ⊕ I. ∎

### 3.2 The upper bounds

**Lemma 3.2.** (a) V̂, L̂ and Ê lie in FW_m.
(b) If X̄ is a sum of vvᵀ with v real and |supp v| ≤ r (the empty sum if
X̄ = 0), then T ∈ TCP^{max{m, r, 2}}.

*Proof.* (a) Let ς_ab be the sign of X̄_ab. Then

  V_main = Σ_{a<b} γ|X̄_ab|(e_{(a,p)} + ς_ab e_{(b,p)})(e_{(a,p)} + ς_ab e_{(b,p)})ᵀ
           + ⊕_a ( Q′ + γ(X̄_aa − Σ_{b≠a}|X̄_ab|) e_p e_pᵀ ).

The first sum is in FW₂. Each block is m × m, and it is PSD because
γΣ_{b≠a}|X̄_ab| ≤ γ(n − 1) ≤ 2c₀² ≤ c_V/2 and Q′ ⪰ V ⪰ c_V I. So each
block is in FW_m. The same splitting works for L′ (blocks
L − s(n − 1)e_p e_pᵀ ⪰ (δ − c₀)I ⪰ 0) and for E′ (blocks
E − sΣ_{b≠a}|X̄_ab| e_p e_pᵀ ⪰ (c_E − c₀)I ⪰ 0). The auxiliary identity is
in FW₁.

(b) Q ∈ 𝒦 and α′ ≥ α, so Q′ = Q + (α′ − α)I ∈ 𝒦. Write
Q′ = Σ_ρ z_ρ z_ρᵀ with real z_ρ whose supports S_ρ are admissible. For each
ρ, fix integers q^ρ_i (i ∈ S_ρ) with q^ρ_i − q^ρ_j ≥ h_ij. Consider the
following atoms of order d.
1. For each block a and each ρ, the atom a(x, y) with
   x_{(a,i)} = |z_i|^{1/2} t^{q_i/2} and
   y_{(a,i)} = sgn(z_i)|z_i|^{1/2} t^{−q_i/2} for i ∈ S_ρ (writing z = z_ρ,
   q = q^ρ), and zero elsewhere. Then x ⊙ y = x ⊙ conj(y) is z_ρ placed in
   block a. Its population entry at ((a,i),(a,j)) is |z_i||z_j|t^{q_i − q_j},
   and its width is |S_ρ| ≤ m.
2. For each v in the decomposition of X̄, the atom with
   x_{(a,p)} = (γ^{1/2}|v_a|)^{1/2}, y_{(a,p)} = sgn(v_a)x_{(a,p)}, and zero
   elsewhere. Then x ⊙ y = γ^{1/2}v on the p coordinates, the population
   entry at ((a,p),(b,p)) is γ|v_a||v_b|, and the width is |supp v| ≤ r.
3. For each auxiliary coordinate u, the atom a(e_u, e_u).

The coherences of these atoms sum to I_n ⊗ Q′ + γX̄ ⊗ e_p e_pᵀ on the main
coordinates and to I on the auxiliary ones, that is, to V̂ in both slots
(all vectors are real). Let Π be the sum of their populations. Its diagonal
is that of V̂, which is that of P̂. Off the diagonal:
- at ((a,i),(a,j)), i ≠ j: since 0 < t < 1 and q_i − q_j ≥ h_ij,
  Π ≤ t^{h_ij}Σ_ρ|z_{ρ,i}||z_{ρ,j}| ≤ t^{h_ij}(Q′_iiQ′_jj)^{1/2} ≤ q_max t^{h_ij}
  ≤ κ coef_ij t^{h_ij} ≤ κP_ij(t) ≤ (1 + κ)P_ij(t), by Cauchy–Schwarz,
  α′ ≤ α + 1 and Lemma 2.6(a);
- at ((a,p),(b,p)), a ≠ b: Π ≤ γ(X̄_aaX̄_bb)^{1/2} ≤ γ = 2s² ≤ s ≤ s(1 + D_pp);
- every other off-diagonal entry of Π is 0.
So P̂ − Π is entrywise nonnegative with zero diagonal, and
(P̂ − Π, 0, 0) ∈ TCP² by Lemma 1.4(d). Hence T ∈ TCP^{max{m,r,2}}. ∎

### 3.3 The extraction

Seed constants:

  C₀ := (1 + κ)col_max + D_max + 2,  τ₀ := (C₀ + 1)^{−m}/2,  C_z := (q_max + 2)^{1/2},
  C₁ := 24m²C_z + 1,  C₅ := C_W²(C₁ + 1),  C₆ := C₅/(2c₀²).

**Lemma 3.3 (robust extraction).** Let n and X̄ be as in 3.1. Let k ≥ 1,
0 < τ ≤ τ₀, t := τ^{2m+1}, ρ := t², and α ≤ α′ ≤ α + ρ. Let
T = (P̂, V̂, V̂) be the triple of Lemma 3.1. Suppose T′ = (P′, V′, V″) of
order 2mn lies in TCP^k and satisfies |P′_uv − P̂_uv| ≤ ρ and
|V′_uv − V̂_uv| ≤ ρ for all main coordinates u, v. Then
dist_F(X̄, FW_k) ≤ C₆n⁵τ.

*Proof.* By Lemma 1.4(c), T′ = Σ_{s=1}^{N} a(x_s, y_s) with
N ≤ 3(2mn)² = 12m²n² atoms, each of width at most k. Put z_s := x_s ⊙ y_s.
Then V′ = Σ_s z_s z_s*, and for all coordinates u, v and every s,

  |x_{s,u}|²|y_{s,v}|² ≤ P′_uv.   (1)

*Size of entries.* For a main coordinate u = (a, i) with i ∈ Ω,
Lemma 3.1(b) gives V̂_uu = Q′_ii + [i = p]γX̄_aa ≤ (V_ii + α + ρ) + γ, so
Σ_s|z_{s,u}|² = V′_uu ≤ V̂_uu + ρ ≤ (V_ii + α + ρ) + γ + ρ ≤ C_z²,
using V_ii + α + 1 ≤ q_max, ρ ≤ 1/2 and γ ≤ 2c₀² ≤ 1/2. So |z_{s,u}| ≤ C_z.

*Cropping.* Let z̃_s be z_s with every main entry of modulus less than τ,
and every auxiliary entry, set to 0. For main u, v,
|z_{s,u}conj(z_{s,v}) − z̃_{s,u}conj(z̃_{s,v})| ≤ 2τC_z. So for
Ṽ := Σ_s z̃_s z̃_s*,

  |Ṽ_uv − V̂_uv| ≤ 2τC_zN + ρ ≤ C₁n²τ  for all main u, v,   (2)

since ρ = t² ≤ τ. Write z̃_{s,a} ∈ C^Ω for the block-a part of z̃_s and
S_{s,a} for its support. Say that atom s *visits* block a if z̃_{s,a} ≠ 0.
Since supp z̃_s ⊆ supp x_s ∩ supp y_s, an atom visits at most k blocks.

*Population bounds.* By Lemma 3.1(b), Lemma 2.6(a)(b) and ρ = t² ≤ t^h
for h ≤ 1, the first bound holds for every block a and all i ≠ j in Ω,
and the last three hold for all distinct blocks a ≠ b with only their
indicated restrictions on i, j ∈ Ω (including i = j ≠ p in the fourth):

  P′_{(a,i),(a,j)} ≤ (1 + κ)col_j t^{h_ij} + ρ ≤ (C₀ + 1)t^{h_ij}   (every a, i ≠ j),
  P′_{(a,i),(b,p)} ≤ s t^{a_ip} + ρ ≤ (C₀ + 1)t^{h_ip}              (a ≠ b, i ≠ p),
  P′_{(b,p),(a,j)} ≤ s D_pj + ρ ≤ (C₀ + 1)t^{h_pj}                  (a ≠ b, j ≠ p),
  P′_{(a,i),(b,j)} ≤ ρ                                                (a ≠ b, i ≠ p, j ≠ p).   (3)

The first line follows from Lemma 3.1(b)(i) independently of b (so it
holds for n = 1 as well). The second line uses Lemma 3.1(b)(iii),
h_ip ≤ a_ip (take z = p in the minimum) and s ≤ 1. For the third, by
Lemma 3.1(b)(iii): if D_pj ≠ 0 then h_pj ≤ 0 and sD_pj ≤ D_max t^{h_pj};
if D_pj = 0, the left side is at most ρ ≤ t^{h_pj}. For the fourth,
Lemma 3.1(b)(iii) gives P̂_{(a,i),(b,j)} = 0 whenever a ≠ b, i ≠ p and
j ≠ p (even when i = j), so both P′_{(a,i),(b,j)} and P′_{(b,j),(a,i)}
are at most ρ.

*Claim 1: every S_{s,a} is admissible.* Otherwise, by Lemma 1.6 there is a
simple cycle i₁ → … → i_l → i₁ in S_{s,a} (2 ≤ l ≤ m) with h-sum at least 1
(the h are integers). Every entry of z_s on the cycle has modulus at least
τ. Multiply (1) along the cycle. Each coordinate occurs once as a tail and
once as a head, so with (3),

  τ^{2l} ≤ Π_r|z_{s,(a,i_r)}|² = Π_r|x_{s,(a,i_r)}|²|y_{s,(a,i_{r+1})}|²
        ≤ (C₀ + 1)^l t^{h-sum} ≤ (C₀ + 1)^m t.

As τ^{2m} ≤ τ^{2l} and t = τ^{2m+1}, this gives 1 ≤ (C₀ + 1)^m τ ≤ 1/2,
which is impossible.

*Claim 2: an atom visiting two blocks a ≠ b has no i ∈ S_{s,a} and
j ∈ S_{s,b} with i ≠ p and j ≠ p.* Otherwise (1) and the last line of (3)
give τ⁴ ≤ |z_{s,(a,i)}|²|z_{s,(b,j)}|² ≤ P′_{(a,i),(b,j)}P′_{(b,j),(a,i)}
≤ ρ² = t⁴, but t < τ.

*Claim 3: if atom s visits at least two blocks, then S_{s,a} ∪ {p} is
admissible for every visited block a.* If p ∈ S_{s,a}, this is Claim 1.
Otherwise S_{s,a} contains some i ≠ p. Take another visited block b; by
Claim 2, S_{s,b} = {p}. If S_{s,a} ∪ {p} were not admissible, it would
contain a simple cycle of positive h-sum. By Claim 1 that cycle passes
through p, so it is p → j₁ → … → j_r → p with distinct j_i ∈ S_{s,a},
r ≥ 1 and r + 1 ≤ m. Multiply (1) along the coordinate cycle
(b,p) → (a,j₁) → … → (a,j_r) → (b,p), all of whose z-entries have modulus
at least τ, and use the first three lines of (3):

  τ^{2(r+1)} ≤ |z_{s,(b,p)}|² Π_i|z_{s,(a,j_i)}|² ≤ (C₀ + 1)^{r+1} t^{h-sum} ≤ (C₀ + 1)^m t,

the same contradiction as in Claim 1.

*The Gram matrix.* Let 𝓜 be the set of atoms that visit at least two
blocks. For s ∈ 𝓜 define b_s ∈ Cⁿ by b_{s,a} := (Wz̃_{s,a})_p, which is
zero for unvisited a. Put G := Σ_{s∈𝓜} b_s b_s*. Each b_s has at most k
nonzero entries. By Claim 3 with (W4), and by Claim 1 with (W1),

  |b_{s,a}|² ≤ z̃_{s,a}*Wz̃_{s,a} (s ∈ 𝓜),   z̃_{s,a}*Wz̃_{s,a} ≥ 0 (all s, a).   (4)

For blocks a, b, let Ṽ_ab := Σ_s z̃_{s,a}z̃_{s,b}*, the (a,b) block of Ṽ.
For a ≠ b only atoms of 𝓜 contribute, and W is real symmetric, so

  G_ab = Σ_{s∈𝓜}(Wz̃_{s,a})_p conj((Wz̃_{s,b})_p) = (WṼ_abW)_pp.

By (2), Ṽ_ab differs entrywise from the (a,b) block of V̂, which is
γX̄_ab e_p e_pᵀ, by at most C₁n²τ. Since W_pp = 1,
|G_ab − γX̄_ab| ≤ (Σ_i|W_pi|)² C₁n²τ ≤ C₅n²τ. On the diagonal, by (4),
(2), (W2) and Q′ = Q + (α′ − α)I,

  G_aa ≤ Σ_s z̃_{s,a}*Wz̃_{s,a} = Tr(WṼ_aa)
       ≤ Tr(W(Q′ + γX̄_aa e_p e_pᵀ)) + C_W C₁n²τ
       = (α′ − α)Tr W + γX̄_aa + C_W C₁n²τ ≤ γX̄_aa + C₅n²τ,

since 0 ≤ Tr W ≤ C_W and α′ − α ≤ ρ ≤ τ.

*Conclusion.* By Lemma 1.1(a), Re G ∈ FW_k. Re G has the same diagonal as
G, and |Re G_ab − γX̄_ab| ≤ |G_ab − γX̄_ab|. Put

  X̂ := (Re G)/γ + diag(max{0, X̄_aa − G_aa/γ}) ∈ FW_k   (k ≥ 1).

Off the diagonal, |X̂_ab − X̄_ab| ≤ C₅n²τ/γ. On the diagonal,
X̂_aa − X̄_aa = max{G_aa/γ − X̄_aa, 0} ∈ [0, C₅n²τ/γ]. Hence
‖X̂ − X̄‖_F ≤ n·C₅n²τ/γ = C₆n⁵τ, because γ = 2c₀²/n². ∎

### 3.4 Normalization and noise

**Lemma 3.4.** Let Ô = (Â, L̂, L̂) and Î = (D̂, Ê, Ê) be real PPT triples of
order d ≥ 2 with product triple T = (P̂, V̂, V̂). Suppose every column sum c_j
of Â and every D̂_jj is positive. Let 0 ≤ ν ≤ 1/2 and 0 < ε ≤ 1/2. Let g and
g′ be positive vectors with

  1 − ν ≤ c_j g_j² ≤ 1,  1 − ν ≤ f_j g′_j² ≤ 1,  where f_j := Σ_i g_i^{−2}D̂_ij > 0.

Put G = diag(g), G′ = diag(g′), λ_j := 1 − c_j g_j², λ′_j := 1 − f_j g′_j²,
Λ = diag(λ), Λ′ = diag(λ′), and

  A₁ := (1 − ε)(ÂG² + Λ) + εJ/d,             B₁ := (1 − ε)(GL̂G + Λ) + εI/d,
  A₂ := (1 − ε)(G^{−2}D̂G′² + Λ′) + εJ/d,     B₂ := (1 − ε)(G^{−1}G′ÊG′G^{−1} + Λ′) + εI/d.

(a) Φ₁ := Φ_{A₁,B₁,B₁} and Φ₂ := Φ_{A₂,B₂,B₂} are real DOC channels. Their
Choi matrices and partially transposed Choi matrices are ⪰ (ε/d)I.
(b) The triple of Φ₁ ∘ Φ₂ is

  T_fin = (1 − ε)²(P̂G′², G′V̂G′, G′V̂G′) + (N, dg N, dg N),

with N entrywise nonnegative and N_ij ≤ g′_j²(ν + ε)M₀. Here
M₀ := 4f_hi(1 + Â_hi/c_lo) + 2c_hi D̂_hi, with f_hi := max f_j,
c_lo := min c_j and c_hi := max c_j, and Â_hi, D̂_hi the largest entries of
Â and D̂.
(c) B₁ ∈ FW_k whenever L̂ ∈ FW_k, and B₂ ∈ FW_k whenever Ê ∈ FW_k (k ≥ 1).

*Proof.* (a) The triple (ÂG² + Λ, GL̂G + Λ, GL̂G + Λ) satisfies
Lemma 1.2(b). Its population is ≥ 0, since λ_j ≥ 0. Its diagonals agree
(Â_jj g_j² + λ_j on both sides, as Â_jj = L̂_jj). GL̂G + Λ ⪰ 0. For i ≠ j,
(Â_ij g_j²)(Â_ji g_i²) ≥ (g_i g_j L̂_ij)². In the same way the triple
(G^{−2}D̂G′² + Λ′, G^{−1}G′ÊG′G^{−1} + Λ′, same) satisfies Lemma 1.2(b),
using (g_i^{−2}D̂_ij g′_j²)(g_j^{−2}D̂_ji g′_i²) ≥
(g′_i g′_j Ê_ij/(g_i g_j))². The columns of ÂG² + Λ sum to
c_j g_j² + λ_j = 1, and those of G^{−2}D̂G′² + Λ′ sum to
f_j g′_j² + λ′_j = 1. So both are trace preserving, and so are their
mixtures with Δ. The Choi matrix of each mixture is (1 − ε) times a PSD
matrix plus εI/d, and the same holds after partial transposition.

(b) Put A″ := ÂG² + Λ and D″ := G^{−2}D̂G′² + Λ′. Both are column
stochastic, so JD″ = J. With J² = dJ,

  A₁A₂ = (1 − ε)²A″D″ + ε(1 − ε)A″J/d + εJ/d,
  A″D″ = ÂD̂G′² + ÂG²Λ′ + ΛG^{−2}D̂G′² + ΛΛ′.

So A₁A₂ = (1 − ε)²P̂G′² + N with
N := (1 − ε)²(ÂG²Λ′ + ΛG^{−2}D̂G′² + ΛΛ′) + ε(1 − ε)A″J/d + εJ/d ≥ 0. By
Lemma 1.3, the product coherence has the diagonal of A₁A₂, which is
(1 − ε)²g′_i²V̂_ii + N_ii, and off-diagonal entries
2(B₁)_ij(B₂)_ij = 2(1 − ε)² g_i g_j L̂_ij · g′_i g′_j Ê_ij/(g_i g_j)
= (1 − ε)² g′_i g′_j V̂_ij. For the bound, use g_j² ≤ 1/c_j,
g_i^{−2} ≤ 2c_i, g′_j^{−2} ≤ 2f_j, λ, λ′ ≤ ν, the fact that the entries of
the column-stochastic A″ are at most 1, and the fact that its row sums are
at most d. Then

  N_ij/g′_j² ≤ 2f_jÂ_hiν/c_lo + 2νc_iD̂_hi + 2f_jν + 2f_jε + 2f_jε ≤ (ν + ε)M₀.

(c) B₁ is (1 − ε)GL̂G plus the nonnegative diagonal matrix with entries
(1 − ε)λ_j + ε/d ≥ 0. Use Lemma 1.5(b) and the fact that every nonnegative
diagonal matrix lies in FW₁ ⊆ FW_k (for k ≥ 1). The same argument applies
to B₂, whose diagonal addition has entries (1 − ε)λ′_j + ε/d ≥ 0. ∎

### 3.5 The dual functional (limit form)

This subsection is not needed for Theorem A. It isolates the linear algebra
behind Lemma 3.3 as an explicit certificate, which the external script uses on
synthetic seeds. Call a set Σ of main coordinates *k-allowed* if either
(i) it lies in one block a and its block part is admissible, or (ii) it
visits between 2 and k blocks, at most one block part contains a coordinate
other than p, and every block part together with p is admissible. Let
𝒦^enc_k be the cone of finite sums of PSD matrices supported on k-allowed
sets. Claims 1 to 3 say that, for small t, the cropped atoms of any TCP^k
decomposition near T have k-allowed supports.

**Corollary 3.5.** Let k ≥ 1 be an integer, and let T be real symmetric
n × n with vᵀTv ≥ 0 for every k-sparse real v. Put w := We_p, and define
the symmetric matrix 𝓛_T on the main coordinates by the blocks
(𝓛_T)_ab := T_ab wwᵀ (a ≠ b) and (𝓛_T)_aa := T_aa W. Then:
(a) z*𝓛_T z ≥ 0 for every complex z with k-allowed support, so
Tr(𝓛_T Z) ≥ 0 on 𝒦^enc_k;
(b) Tr(𝓛_T V_main) = γ Tr(T X̄) when α′ = α.
Consequently, for k ≥ 1, V_main ∈ 𝒦^enc_k (with α′ = α) implies X̄ ∈ FW_k.
Conversely, X̄ ∈ FW_r implies V_main ∈ 𝒦^enc_{max(r, a_max)}, where
a_max ≤ m is the largest size of an admissible set.

*Proof.* (a) Put b_a := wᵀz_a = (Wz_a)_p. Then
z*𝓛_T z = b*Tb + Σ_a T_aa(z_a*Wz_a − |b_a|²). Since k ≥ 1, b has at most k
nonzero entries (in case (i), at most one), so b*Tb ≥ 0, and T_aa ≥ 0
because 1-sparse vectors are k-sparse. In case (i),
z*𝓛_T z = T_aa z_a*Wz_a ≥ 0 by (W1). In case (ii), z_a*Wz_a ≥ |b_a|² by
(W4). (b) The (a,b) block of V_main is
γX̄_ab e_p e_pᵀ for a ≠ b, and Q + γX̄_aa e_p e_pᵀ for a = b. With W_pp = 1
and (W2), Tr(𝓛_T V_main) = Σ_{a≠b} T_ab γX̄_ab + Σ_a T_aa γX̄_aa. For the
consequence: if X̄ ∉ FW_k, separation from the closed convex cone FW_k
(Lemma 1.1(b)) gives a symmetric T with Tr(TZ) ≥ 0 on FW_k, hence
vᵀTv ≥ 0 for k-sparse v, and Tr(TX̄) < 0. Complex k-sparse vectors are
covered by Lemma 1.1(c). Then Tr(𝓛_T V_main) < 0 and V_main ∉ 𝒦^enc_k. The converse is the
decomposition in the proof of Lemma 3.2(b): the pieces of Q in each block,
and γvvᵀ on the p coordinates for each vector v of X̄. ∎

### 3.6 Theorem A

**Theorem A.** Let m = |Ω|. For every n ≥ 1 and every real PSD n × n
matrix X, there are real PPT DOC channels Φ₁ and Φ₂ on M_{2mn}(C) with the
following properties. Both have positive definite Choi matrix and positive
definite partially transposed Choi matrix. Φ₁ ∘ Φ₂ is EB. Both coherence
matrices of Φ₁ ∘ Φ₂, and the coherence matrices of Φ₁ and Φ₂, lie in FW_m.
The TCP width w of Φ₁ ∘ Φ₂ satisfies fw(X) ≤ w ≤ max{m, fw(X)}.

*Proof.* Let f = fw(X). If X = 0, put X̄ = 0; otherwise put
X̄ = X/max_a X_aa. Then X̄ is PSD with X̄_aa ≤ 1, and fw(X̄) = f. Let η be
the least of dist_F(X̄, FW_k) over 1 ≤ k < f (η := 1 if f ≤ 1). η > 0
because each FW_k is closed and does not contain X̄. Choose τ ∈ (0, τ₀]
with C₆n⁵τ < η, and put t = τ^{2m+1}, ρ = t² and α′ = α. Form Ô, Î and T
as in 3.1. Every column sum c_j of Â is at least 1 (Â_jj = 1), and
D̂_jj > 0. Apply Lemma 3.4 with g_j = c_j^{−1/2}, g′_j = f_j^{−1/2} (so
ν = 0 and Λ = Λ′ = 0), and with ε ∈ (0, 1/2] so small that 4εM₀ ≤ ρ. This
gives Φ₁ and Φ₂.

They are real DOC channels, strictly PPT by Lemma 3.4(a). Their coherence
matrices are in FW_m by Lemma 3.2(a) and Lemma 3.4(c). By Lemma 3.4(b),
the triple of Φ₁ ∘ Φ₂ is T_fin = (1 − ε)²(P̂G′², G′V̂G′, G′V̂G′) +
(N, dg N, dg N), with N ≥ 0.

*Upper bound.* X̄ is a sum of vvᵀ with real v and |supp v| ≤ f (the empty
sum when f = 0). By
Lemma 3.2(b), T ∈ TCP^{max{m,f}}, using m ≥ 3. By Lemmas 1.5(b) and
1.4(e), (1 − ε)²(P̂G′², G′V̂G′, G′V̂G′) ∈ TCP^{max{m,f}}, and
(N, dg N, dg N) ∈ TCP². So T_fin ∈ TCP^{max{m,f}}: Φ₁ ∘ Φ₂ is EB by
Lemma 1.4(a), and w ≤ max{m, f}. Both coherence matrices of Φ₁ ∘ Φ₂ equal
(1 − ε)²G′V̂G′ + dg N ∈ FW_m, by Lemma 3.2(a) and Lemma 1.5(b).

*Lower bound.* T_fin ≠ 0, so w ≥ 1, which settles f ≤ 1. Let 1 ≤ k < f
and suppose T_fin = (A_fin, V_fin, V_fin) ∈ TCP^k. By Lemmas 1.5(b) and
1.4(e), the triple

  T″ := (1 − ε)^{−2}(A_fin G′^{−2}, G′^{−1}V_fin G′^{−1}, same) = T + (Ñ, dg Ñ, dg Ñ),
  Ñ_ij := N_ij/((1 − ε)² g′_j²),

lies in TCP^k, and 0 ≤ Ñ_ij ≤ 4εM₀ ≤ ρ (using (1 − ε)^{−2} ≤ 4). So T″
meets the hypotheses of Lemma 3.3, which gives
dist_F(X̄, FW_k) ≤ C₆n⁵τ < η, contradicting the choice of η. Hence w ≥ f. ∎

In particular w = fw(X) whenever fw(X) ≥ m. This is part (A) of the
Theorem.

## 4. Factor width is hard within the factor 1 + 1/256 (Theorem B)

### 4.1 The source problem

An E3-CNF formula φ is a conjunction of M ≥ 1 clauses, each a disjunction of
exactly three literals; a clause may repeat a variable. By Håstad's theorem
(Section 6, with ε = 1/16), it is NP-hard to distinguish
(YES) φ is satisfiable, from
(NO) every assignment falsifies at least M/16 clauses of φ.
That is, every language in NP has a polynomial-time map to E3-CNF formulas
that sends members to YES formulas and non-members to NO formulas.

### 4.2 The matrix Y_φ

Let x_1, …, x_v be the variables occurring in φ (so v ≤ 3M). Write the r-th
literal of clause c as ε_{c,r}x_{j(c,r)}, with ε_{c,r} = +1 for a variable
and −1 for a negated variable. The index set I consists of 1, …, v, an
index g, two indices (c,1) and (c,2) for each clause c, and 6M further
*dummy* indices. Its size is h := v + 1 + 8M. For each clause c, put

  C_c := Σ_{r=1}^{3} ε_{c,r}e_{j(c,r)} + e_g + e_{(c,1)} + e_{(c,2)} ∈ Z^I,

a signed sum of six coordinate vectors, its *slots*. Let C be the M × h
matrix with these rows. The weight d_i of i ∈ I is: for i ≤ v, the number
of slots it occupies; d_g := M; and d_i := 1 for the other 8M indices.
Then Σ_i d_i = 3M + M + 2M + 6M = 12M, every d_i ≥ 1, and the number of
clauses in which i occupies a slot is at most d_i.

Let N := 25M + 1, and let F: R × R^I → R^N be the linear map whose
coordinates are, in order: a (coordinate 0); then, for each i ∈ I, d_i
copies of the pair (a + u_i, a − u_i); then the M coordinates of Cu. F is
injective. Put

  f := F(1, 0),  Ru := F(0, u),  L := 12M,  Y_φ := ffᵀ + L RRᵀ,
  k := 12M + 1,  K := ⌊(1 + 1/256)k⌋ = k + ⌊k/256⌋.

Y_φ is an integer PSD matrix of order N. Each row of R has squared norm at
most 36 (a clause row is a signed sum of six coordinate vectors, so its
absolute entries sum to at most 6, with cancellation when opposite literals
of a repeated variable occur), so the entries of Y_φ are at most 432M + 1
in modulus. (Y_φ)_00 = 1 because row 0 of R is zero. With
Λ₀ := diag(1, L, …, L), Y_φ = FΛ₀Fᵀ.

**Lemma 4.1.** (a) For s_1, …, s_4 ∈ {±1}, there are f_1, f_2 ∈ {±1} with
s_1 + s_2 + s_3 + s_4 + f_1 + f_2 = 0 if and only if the s_i are not all
equal.
(b) For σ ∈ {±1}^I, let x_j be true exactly when σ_j = −σ_g. If clause c is
falsified by this assignment, then (Cσ)_c ≠ 0.
(c) If φ is satisfiable, there is σ ∈ {±1}^I with Cσ = 0.

*Proof.* (a) The sum of the s_i is ±4 if they are all equal, and 0 or ±2
otherwise; f_1 + f_2 ∈ {0, ±2}. (b) The literal εx_j is false exactly when
εσ_j = σ_g. So c is falsified exactly when the four signs
ε_{c,r}σ_{j(c,r)} (r = 1, 2, 3) and σ_g are equal, and then
(Cσ)_c = ±4 + σ_{(c,1)} + σ_{(c,2)} ≠ 0. (c) Fix a satisfying assignment.
Put σ_g = 1, σ_j = −1 for the true variables and +1 for the false ones. In
every clause the four signs are then not all equal, so by (a) the private
signs σ_{(c,1)}, σ_{(c,2)} can be chosen with (Cσ)_c = 0. Dummies get +1. ∎

### 4.3 The two directions

**Lemma 4.2 (YES).** If σ ∈ {±1}^I and Cσ = 0, then Y_φ ∈ FW_k.

*Proof.* F(1, σ) and F(1, −σ) have exactly k nonzero coordinates:
coordinate 0, one coordinate in each of the 12M pairs (1 ± σ_i ∈ {0, 2}),
and none of the last M. Half the sum of their outer products is
ffᵀ + RσσᵀRᵀ. It remains to decompose R(LI − σσᵀ)Rᵀ. Now

  LI − σσᵀ = (L − h)I + Σ_{i<j}(σ_ie_i − σ_je_j)(σ_ie_i − σ_je_j)ᵀ,

since the sum over pairs has diagonal entries h − 1 and off-diagonal
entries −σ_iσ_j. Also L − h = 4M − v − 1 ≥ 0. Re_i has at most 2d_i + M
nonzero coordinates, and R(σ_ie_i − σ_je_j) at most 2(d_i + d_j) + M. Two
different indices have d_i + d_j ≤ 4M (the weights of 1, …, v sum to 3M,
d_g = M, and the others are 1), so all these vectors have at most
9M ≤ k nonzero coordinates. ∎

**Lemma 4.3 (NO).** Suppose that for every σ ∈ {±1}^I at least M/16 of the
numbers (Cσ)_c are nonzero. Let P be the orthogonal projector of R^N onto
the orthogonal complement of the range of F, and put T := 81P − e_0e_0ᵀ.
Then:
(a) v*Tv ≥ 0 for every complex v with at most K nonzero coordinates;
(b) Tr(TY_φ) = −1;
(c) fw(Y_φ) > (1 + 1/256)k, and with y := max_i (Y_φ)_ii,
dist_F(Y_φ/y, FW_K) ≥ 1/(y(81N^{1/2} + 1)).

*Proof.* (a) Extend F complex-linearly. Write v = F(a, u) + Pv with a ∈ C
and u ∈ C^I, and put e := ‖Pv‖₂. Every coordinate of Pv has modulus at most
e. Since v_0 = a + (Pv)_0, it suffices to show |a| ≤ 8e: then |v_0| ≤ 9e and
v*Tv = 81e² − |v_0|² ≥ 0. Suppose |a| > 8e.

Coordinate 0 is in supp(v), as |v_0| ≥ |a| − e > 0. Each pair has a
coordinate in supp(v): if both v-coordinates of a pair vanished, then
|a + u_i| ≤ e and |a − u_i| ≤ e, so 2|a| ≤ 2e. Let ξ be the number of pairs
with both coordinates in supp(v), and ζ the number of the last M
coordinates in supp(v). Then K ≥ |supp v| ≥ 1 + 12M + ξ + ζ, so
ξ + ζ ≤ K − k = ⌊k/256⌋.

Call i ∈ I *exceptional* if all d_i of its pairs have both coordinates in
supp(v). The exceptional indices have total weight at most ξ. For a
non-exceptional i, some coordinate a + ςu_i (ς = ±1) of F(a, u) lies
outside supp(v), so it equals minus a coordinate of Pv, and
|u_i − σ_ia| ≤ e with σ_i := −ς. Put σ_i := 1 for exceptional i. Now let c
be a clause none of whose slots is occupied by an exceptional index, and
whose coordinate is outside supp(v). Then |(Cu)_c| ≤ e, and
(Cu)_c − a(Cσ)_c is a signed sum of six numbers u_i − σ_ia. So
|a||(Cσ)_c| ≤ 7e < |a|, and since (Cσ)_c is an integer, (Cσ)_c = 0. The
remaining clauses number at most ζ plus the number of clauses in which an
exceptional index occupies a slot, and the latter is at most the total
weight of the exceptional indices. So at most
ξ + ζ ≤ ⌊(12M + 1)/256⌋ of the (Cσ)_c are nonzero. But
(12M + 1)/256 < 16M/256 = M/16, contradicting the hypothesis.

(b) PY_φ = PFΛ₀Fᵀ = 0, and (Y_φ)_00 = 1.

(c) By (a) and Lemma 1.1(c), Tr(TZ) ≥ 0 for all Z ∈ FW_K. With (b),
Y_φ ∉ FW_K, so fw(Y_φ) ≥ K + 1 > (1 + 1/256)k. For Z ∈ FW_K also
yZ ∈ FW_K, and
1 ≤ Tr(T(yZ − Y_φ)) ≤ ‖T‖_F · y‖Z − Y_φ/y‖_F, with
‖T‖_F ≤ 81‖P‖_F + 1 ≤ 81N^{1/2} + 1. ∎

**Theorem B.** Given a rational real PSD matrix X and an integer k, it is
NP-hard under polynomial-time many-one reductions to distinguish fw(X) ≤ k
from fw(X) > (1 + 1/256)k. This remains true under the promise k ≥ k_min,
for any fixed k_min.

*Proof.* Map φ to (Y_φ, 12M + 1). This takes polynomial time: Y_φ is an
integer matrix of order 25M + 1 with entries of O(log M) bits. If φ is a
YES formula, Lemmas 4.1(c) and 4.2 give fw(Y_φ) ≤ k. If φ is a NO formula,
then by Lemma 4.1(b) every σ has at least M/16 nonzero (Cσ)_c, and
Lemma 4.3(c) gives fw(Y_φ) > (1 + 1/256)k.

For the promise, put r := max{1, ⌈k_min⌉}, a fixed positive integer, and
let φ^{(r)} be the conjunction of r copies of φ on disjoint variable sets.
It has rM ≥ M ≥ 1 clauses. It is satisfiable if φ is, and if every
assignment of φ falsifies at least M/16 clauses, every assignment of
φ^{(r)} falsifies at least rM/16 of its clauses. Mapping φ to φ^{(r)}
gives k = 12rM + 1 ≥ 12r + 1 > r ≥ k_min. ∎

With k_min = m this is part (B) of the Theorem.

## 5. Transport to compositions of two rational strictly PPT channels (Theorem C)

**Theorem C.** There is a polynomial-time map from E3-CNF formulas to
triples (Φ₁, Φ₂, k), where Φ₁ and Φ₂ are real DOC channels given by rational
triples of a common order and k is an integer, such that always
(P1) Φ₁ and Φ₂ are strictly PPT;
(P2) Φ₁ ∘ Φ₂ is EB;
(P3) both coherence matrices of Φ₁ ∘ Φ₂ have factor width at most m;
(P4) k ≥ m;
and such that the TCP width w of Φ₁ ∘ Φ₂ satisfies w ≤ k if φ is a YES
formula, and w > (1 + 1/256)k if φ is a NO formula. Consequently, the
promise problem of part (C) of the Theorem is NP-hard under polynomial-time
many-one reductions.

*Further seed constants.* For all data of 3.1 with t ∈ (0, 1), the
quantities of Lemma 3.4 for Ô and Î (with ν ≤ 1/2) satisfy

  Â_hi ≤ 1/t,  1 ≤ c_j ≤ (m + 1)/t,  D̂_hi ≤ C₉/t,
  Σ_i D̂_ij ≤ C₁₀/t,  0 < f_j ≤ 2(m + 1)C₁₀/t²,  M₀ ≤ C₁₁/t³,

with C₉ := D_max + α + 3 + κ col_max, C₁₀ := col_max + α + 4 + mκ col_max,
and C₁₁ an integer ≥ 16(m + 1)C₁₀ + 2(m + 1)C₉. To see this: the entries
of Â are t^{a_uz} ≤ 1/t, s ≤ 1, 0 and 1. Column (b,j) of Â contains
A(t)_jj = 1, m entries at most 1/t, and possibly n − 1 entries s summing to
less than 1. An auxiliary column contains two entries 1. The entries of D̂
are entries of D, s ≤ 1, 0, 1, R_ii ≤ α + 1 + γ ≤ α + 2, and
R_ij = κP_ij(t) ≤ κ col_max/t. Hence f_j = Σ_i g_i^{−2}D̂_ij with
g_i^{−2} ≤ 2c_i ≤ 2(m + 1)/t, and f_j ≥ g_j^{−2}D̂_jj > 0. Finally
M₀ ≤ 4·2(m + 1)C₁₀t^{−2}(1 + 1/t) + 2(m + 1)C₉/t² ≤ C₁₁/t³. Let C₁₃ be an
integer ≥ max{1/τ₀, 2C₆}.

*The map.* Input: φ with M₁ clauses.
1. Replace φ by φ^{(m)}, so that M = mM₁ ≥ m. Compute Y = Y_φ of order
   N = 25M + 1, k := 12M + 1 and K := k + ⌊k/256⌋. Put n := N,
   y := max_a Y_aa ≥ 1 and X̄ := Y/y, a rational PSD matrix with X̄_aa ≤ 1.
2. τ := 1/(C₁₃N⁵y(81N + 1)), t := τ^{2m+1}, ρ := t². Then τ ≤ 1/C₁₃ ≤ τ₀
   and C₆n⁵τ ≤ 1/(2y(81N + 1)).
3. Compute a rational α′ with α ≤ α′ ≤ α + ρ.
4. Form the rational triples Ô and Î of 3.1 from n, X̄, t and α′.
5. Put ν := ε := t⁵/(8C₁₁). Compute rationals g_j > 0 with
   1 − ν ≤ c_j g_j² ≤ 1, then the rationals f_j, then rationals g′_j > 0
   with 1 − ν ≤ f_j g′_j² ≤ 1.
6. Output Φ₁ and Φ₂ of Lemma 3.4 (triples (A₁, B₁, B₁) and (A₂, B₂, B₂) of
   order 2mN) and k.

*Polynomial time.* The seed, the constants and m are fixed, so the order
2mN is linear in N. τ, t, ρ, ε and ν have O(m log(Ny)) = O(log M) bits.
Step 3: α is a fixed real algebraic number (Lemma 2.8). Fix its minimal
polynomial μ and rationals l < α < u such that α is the only root of μ in
[l, u]. That root is simple, so μ changes sign at α. Bisection keeps an
interval [l_b, u_b] ∋ α with sgn μ(l_b) = sgn μ(l) ≠ sgn μ(u_b) or
μ(u_b) = 0. After b = O(log(1/ρ)) = O(log M) steps, each an evaluation of
μ at a rational of O(b) bits, u_b − l_b ≤ ρ, and α′ := u_b satisfies
α ≤ α′ ≤ α + ρ. Step 5: for positive rational c, let Z be a positive
integer with Z ≥ 2(c + 1)/ν, and put g := ⌊(Z²/c)^{1/2}⌋/Z, computed as an
integer square root of ⌊Z²/c⌋. Then c^{−1/2} − 1/Z ≤ g ≤ c^{−1/2}, so
1 ≥ cg² ≥ (1 − c^{1/2}/Z)² ≥ 1 − 2c^{1/2}/Z ≥ 1 − ν, and g > 0 because
Z²/c ≥ 4(c + 1)²/(cν²) ≥ 16/ν² > 1. Setting the common denominator
Z := ⌈2(max_j c_j + 1)/ν⌉ gives Z = O(t^{−6}) = M^{O(1)}, and since
c_j ≥ 1 every numerator satisfies 0 < ⌊(Z²/c_j)^{1/2}⌋ ≤ Z, so each g_j
has O(log M) bits. Each f_j is a sum of at most 2mN rationals of O(log M)
bits, so it has O(M log M) bits, and satisfies
min{c_E, 1} ≤ g_j^{−2}D̂_jj ≤ f_j ≤ 2(m + 1)C₁₀/t². For the second pass,
setting Z′ := ⌈2(max_j f_j + 1)/ν⌉ gives Z′ = O(t^{−7}) = M^{O(1)}, and
since f_j is bounded below by the positive seed constant min{c_E, 1}, each
g′_j = ⌊(Z′²/f_j)^{1/2}⌋/Z′ also has O(log M) bits (computed from one
integer division and integer square root on O(M log M)-bit integers). All
entries of A₁, B₁, A₂ and B₂ are then rationals whose bit lengths are
bounded by a fixed polynomial in M. All operations are arithmetic on such numbers, so the map runs in
polynomial time. The algorithm contains the following fixed data, all of
them finite strings: the integer m, the exponents a_uz, the rational
matrices D and E and the rational number δ (which give A(t), L and P(t));
the coordinate p; the polynomial μ and the rationals l and u; the rational
c₀ and the integers κ, C₁₁ and C₁₃. Steps 1 to 6 use no other seed data. In
particular they never use an entry of the real matrix W, whose entries are
not claimed to have a finite description. W enters only through the choice
of p and, by way of C_W, through the integer upper bound C₁₃. The proof
shows that such an algorithm exists; it does not compute this data.

*Properties in all cases.* (P1): Lemma 3.4(a); the triples are real and
rational. (P4): k = 12M + 1 > M ≥ m. By Lemma 3.4(b), the triple of
Φ₁ ∘ Φ₂ is

  T_fin = (1 − ε)²(P̂G′², G′V̂G′, G′V̂G′) + (N, dg N, dg N),  N ≥ 0.   (5)

X̄ is PSD, hence a sum of real vvᵀ with |supp v| ≤ n. By Lemma 3.2(b),
T ∈ TCP^{max{m,n}}. By Lemmas 1.5(b), 1.4(d) and 1.4(e), T_fin is TCP, and
(P2) follows from Lemma 1.4(a). Both coherence matrices of the composition
equal (1 − ε)²G′V̂G′ + dg N ∈ FW_m by Lemma 3.2(a) and Lemma 1.5(b), which
is (P3).

*YES.* By Lemmas 4.1(c) and 4.2, Y ∈ FW_k, so X̄ is a sum of real vvᵀ with
|supp v| ≤ k. By Lemma 3.2(b), T ∈ TCP^{max{m,k,2}} = TCP^k. By (5) and
Lemmas 1.5(b), 1.4(d) and 1.4(e), T_fin ∈ TCP^k (k ≥ 2). So w ≤ k.

*NO.* Suppose T_fin = (A_fin, V_fin, V_fin) ∈ TCP^K. As in the proof of
Theorem A, T″ := (1 − ε)^{−2}(A_fin G′^{−2}, G′^{−1}V_fin G′^{−1}, same)
lies in TCP^K and equals T + (Ñ, dg Ñ, dg Ñ), with

  0 ≤ Ñ_ij = N_ij/((1 − ε)²g′_j²) ≤ 4(ν + ε)M₀ ≤ 4·(t⁵/(4C₁₁))·(C₁₁/t³) = t² = ρ.

Lemma 3.3 (with K in place of k, α ≤ α′ ≤ α + ρ and τ ≤ τ₀) gives
dist_F(X̄, FW_K) ≤ C₆n⁵τ ≤ 1/(2y(81N + 1)). But φ is a NO formula, so by
Lemmas 4.1(b) and 4.3(c), dist_F(X̄, FW_K) ≥ 1/(y(81N^{1/2} + 1)) ≥
1/(y(81N + 1)). This contradiction shows T_fin ∉ TCP^K, so
w ≥ K + 1 > (1 + 1/256)k.

Composing with the reduction of 4.1 from any NP language gives the
hardness. ∎

Theorems A, B and C together prove the Theorem of Section 0.

## 6. Results used without proof

[LPS] A. Lubotzky, R. Phillips, P. Sarnak, *Ramanujan graphs*, Combinatorica
8 (1988), 261–277. Used in 2.3 in this form. For primes p, q ≡ 1 (mod 4)
with p² < q and p a quadratic residue modulo q, the graph X^{p,q} is a
(p + 1)-regular Cayley graph of PSL(2, q) on q(q² − 1)/2 vertices. (Some
lower bound on q is needed: for p = 101 and q = 5 the group has only 60
elements, too few for a simple graph of degree 102.) Every
eigenvalue of its adjacency matrix other than p + 1 has modulus at most
2p^{1/2}, and its girth is at least 2 log_p q. It is applied with p = 17 and
the least prime q > 17^{198} with q ≡ 1 (mod 68) (which exists by
Dirichlet's theorem, and is directly witnessed by the Proth prime
q₀ = 17 · 19657 · 2^{791} + 1 ≥ q). Then p² = 289 < 17^{198} < q. Also
q ≡ 1 (mod 4) and q ≡ 1 (mod 17), so 17 is a square modulo q
by quadratic reciprocity. The girth bound makes the graph simple.

[H] J. Håstad, *Some optimal inapproximability results*, J. ACM 48 (2001),
798–859, Theorem 6.5: for every 0 < ε < 1/8 it is NP-hard to distinguish
satisfiable E3-CNF formulas from formulas in which at most a 7/8 + ε
fraction of clauses can be satisfied simultaneously. It is used in 4.1 with
ε = 1/16; 7/8 + 1/16 = 15/16. The construction of Section 4 allows repeated
variables in a clause, so it applies whichever convention of E3-CNF the
theorem uses.

Standard facts used: Carathéodory's theorem for cones; separation of a point
from a closed convex cone; the Tarski–Seidenberg theorem (only for the
algebraicity of α); Dirichlet's theorem and quadratic reciprocity (to apply
[LPS]); Gershgorin's theorem.

## Appendix A. Finite checks run by the external script

The proof above does not depend on any computation. The external script
recomputes, from data generated inside it, the following finite instances
and identities, and exits non-zero on any failure. It uses about 10 s of
CPU time.

- A1–A5: Lemma 1.2 against directly built Choi matrices and partial
  transposes; Lemma 1.3 against direct composition of maps; Lemma 1.4(a)
  (complex, floating point); Lemma 1.5(a) and trace preservation; and
  Lemma 3.4(a)(b) on random PPT pairs of order 3, by direct composition.
  All exact rational arithmetic except A3.
- B1: Lemma 2.1 on all 201 trees with at most 10 vertices, for the 9 values
  α = 1/10, …, 9/10 and for Δ = maximum degree and Δ = 18: KM = I, the rooted sum, M ≻ 0
  and (1/β)I − M ⪰ 0, all exact. B2: β(4/5, 18) = 1/73,
  11(4/5)^{34} < 1/146, 4·17 < 81, 12·33 = 2·198, (B3), Proth primality of
  q₀ = 17 · 19657 · 2^{791} + 1, and the exact bounds
  2.52 × 10^{735} < m < 2.71 × 10^{735} (with h ∈ {2427, 2428}) for
  Sections 2.3 and 2.9, all exact. B3:
  Lemma 2.2 in its general form on the Heawood graph, the Tutte–Coxeter
  graph and two cycles, over every k-subset.
- C0: Lemma 1.6 on random tables, including the potentials built in its
  proof. C1: the six-track lift of K₃, K₄, C₅ and the Petersen graph:
  (O1)–(O3), Lemma 2.4, Lemma 2.6(b)(c)(d) on every ordered triple, and
  Lemma 2.7 on random maximal admissible sets. C2: on the lifts of K₃, K₄
  and C₅, E ≻ 0, U(E) ⪰ E, V ≻ 0, diag P(t) = col, Lemma 2.6(a) at
  t = 1/3 and 1/7, and the identity for Tr(H̃V_δ) of 2.8, all exact.
- D1–D6: the construction of 3.1 on the lift of K₃ with n = 2 (order 108),
  with all pairs as admissible pieces and α′ := max row sum of |V|
  off the diagonal: PPT (Lemma 3.1(a)), the product entries
  (Lemma 3.1(b)), the splitting of Lemma 3.2(a), the atoms of
  Lemma 3.2(b) in D4 (checking nonnegativity of all 54 main singleton
  remainders and counting all 164 coherence-bearing atoms of width at most
  2—54 pair, 2 X̄, 54 positive main singleton and 54 auxiliary singleton—before
  the residual population P̂ − Π, with rational populations ≤ P̂, equal
  diagonal, and coherences = V̂), and the
  channels of Lemma 3.4 with the integer square-root recipe: rational,
  trace preserving, Choi and partial transpose ⪰ (ε/d)I, and the bound on
  N. All exact, except two steps: the PSD test of the two order-108
  coherence blocks (exact congruence argument plus a floating-point
  eigenvalue check) and the recomputation of the product in D6.
- E1–E4: the extraction mechanism on four synthetic seeds of order 3 and 4
  (Q = Σ_{i<j}(e_i + e_j)(e_i + e_j)ᵀ on the boundary of FW₂, W = 2I − J,
  and sign and diagonal variants), which satisfy (W1)–(W4). For random X
  with fw(X) ∈ {1, 2, 3} and n ∈ {3, 4}, the encoding-cone width of
  V_main lies in [fw X, max(m, fw X)]. The upper end is certified by
  explicit decompositions, and the lower end by the functional of
  Corollary 3.5 checked on every allowed support. Surrogate seeds with
  Q + cI in the interior (violating (W2)) admit width-two decompositions
  for fw(X) = 3; the boundary seed excludes them. The inequalities (4) hold
  on random atom families that obey Claims 1–3, and fail for a block part
  outside the rule.
- F1–F2: the gap lemma (Lemma 4.3) on E3-CNF formulas with at most 8
  clauses (YES and NO), and on two formulas (one YES and one NO) with 22
  clauses where K = k + 1. Every support of size K is covered through
  Appendix B, by exact rational arithmetic.
  Tr(TY) = −1, the YES decomposition of Lemma 4.2 (exact integers),
  Lemma 4.1, and a cross-check of Appendix B against direct eigenvalue
  computations: all 4096 critical supports for one clause, random critical
  and general supports for 2 and 4 clauses.
- G1–G4: the inequalities of Section 4 for M ≤ 10⁵, the integer square-root
  recipe, bisection for α′ on three polynomials, and the noise budget
  4(ν + ε)C₁₁/t³ = t² (exact).

The seed of Section 2 itself (order between 2.52 × 10^{735} and
2.71 × 10^{735}) cannot be built. Its
finite ingredients are checked on small graphs (B, C), the encoding on a
small lifted seed (D), and the extraction on synthetic seeds (E).

## Appendix B. Exact reduction for the finite check of Lemma 4.3(a)

Fix φ, F, P, T as in Lemma 4.3. For S ⊆ {0, …, N − 1}, T[S] ⪰ 0 means that
vᵀTv ≥ 0 for all real v supported on S. By Lemma 1.1(c), real v suffice.

**Lemma B.1.** (a) If 0 ∉ S, then T[S] = 81P[S] ⪰ 0.
(b) If 0 ∈ S, then T[S] ⪰ 0 if and only if μ(S) ≥ 1/81, where

  μ(S) := min{vᵀPv : supp v ⊆ S, v_0 = 1} = min_{a,u} [(1 − a)² + Σ_{j∉S} F(a,u)_j²].

(c) On supports containing 0, μ is monotone: if 0 ∈ S ⊆ S′, then
μ(S) ≥ μ(S′). Since K < N, it suffices to check the sets of size exactly K
that contain 0.
(d) If 0 ∈ S and S misses both coordinates of some pair, then μ(S) ≥ 2/3.

*Proof.* (a) is clear. (b) The condition is 81vᵀPv ≥ v_0² for all v on
S. It is trivial when v_0 = 0, and otherwise scale to v_0 = 1. Also
vᵀPv = dist(v, ran F)², so μ(S) = min over v and over w = F(a, u) of
‖v − w‖². For fixed w, the best v takes v_j = w_j on S ∖ {0}. This leaves
(1 − w_0)² + Σ_{j∉S} w_j², and w_0 = a. (c) For 0 ∈ S ⊆ S′, the larger
support S′ gives a larger set of admissible v with v_0 = 1, and every
support of size at most K containing 0 extends to one of size K containing
0 because K = k + ⌊k/256⌋ < 25M + 1 = N. (d) With 0 ∈ S, the formula in
(b) applies: the two excluded coordinates a ± u_i contribute
(a + u_i)² + (a − u_i)² ≥ 2a², and min_a[(1 − a)² + 2a²] = 2/3. ∎

Now let |S| = K with 0 ∈ S and S meeting every pair. Then
|S| = 1 + 12M + ξ + ζ, with ξ the number of pairs inside S and ζ the number
of clause coordinates in S, so ξ + ζ = E := K − k = ⌊k/256⌋. First take
E = 0, which holds for M ≤ 21. Then S takes exactly one coordinate from each
pair and no clause coordinate, and the excluded coordinate of each copy of
index i is a + ς u_i for a sign ς. The objective is homogeneous in (a, u)
apart from (1 − a)². Writing u = aw (a = 0 gives value ≥ 1),

  μ(S) = min_a [(1 − a)² + a²Γ(S)] = Γ(S)/(1 + Γ(S)),
  Γ(S) := min_w [ Σ_{copies} (1 + ς w_i)² + ‖Cw‖² ].

So T[S] ⪰ 0 if and only if Γ(S) ≥ 1/80. Minimizing over all such S
amounts to minimizing over the sign ς of each copy independently. Since
min_{ς=±1}(1 + ςw)² = (1 − |w|)²,

  Γ_min := min_S Γ(S) = min_w [ Σ_{i∈I} d_i(1 − |w_i|)² + Σ_c (Cw)_c² ].

**Lemma B.2.** Γ_min = min over σ ∈ {±1}^{v+1} (signs of the variables and
of g), s ∈ {−2, 0, 2}^M and w ∈ R^{v+1} of

  Σ_{j ∈ {1..v, g}} d_j(1 − σ_jw_j)² + (1/3)Σ_c (r_cᵀw + s_c)²,
  r_c := Σ_{r=1}^{3} ε_{c,r}e_{j(c,r)} + e_g.

*Proof.* A dummy index occurs in no clause, so its term d_i(1 − |w_i|)²
vanishes at w_i = ±1 without affecting anything else. The indices (c,1)
and (c,2) occur only in clause c, with coefficient +1. For fixed values of
the other variables, put r := r_cᵀw. Their contribution is
min over w₁, w₂ of (1 − |w₁|)² + (1 − |w₂|)² + (r + w₁ + w₂)². Write
(1 − |w|)² = min_{t=±1}(w − t)². For fixed t = (t₁, t₂), the substitution
w = t + δ gives min_δ ‖δ‖² + (r + t₁ + t₂ + 1ᵀδ)² = (r + t₁ + t₂)²/3. Here
s := t₁ + t₂ ranges over {−2, 0, 2}. For the variables and g, write
(1 − |w_j|)² = min_{σ_j=±1}(1 − σ_jw_j)² and exchange the minima. ∎

For fixed (σ, s), the function is a strictly convex quadratic in w with
normal matrix A = diag(d) + (1/3)Σ_c r_c r_cᵀ (independent of σ and s). Its
minimum is const − bᵀA^{−1}b, with b = Σ_j d_jσ_je_j − (1/3)Σ_c s_c r_c and
const = Σ_j d_j + (1/3)Σ_c s_c². The external script evaluates this exactly, using
integer adjugates, over all (σ, s). Identical clauses are grouped, since
only the multiset of their s-values matters. It confirms Γ_min ≥ 1/80 for
every NO formula tested and Γ_min = 0 for every YES formula, as Lemma 4.3
and Lemma 4.2 predict.

For E ≥ 1, an extra coordinate of S either completes a pair of some copy
of index i, which removes that copy's term (d_i ↦ d_i − 1; for an index
(c,r) or a clause coordinate this removes clause c's term), or does
nothing (a dummy). Γ only decreases when terms are removed, so the minimum
over supports is the minimum over all ways of removing E terms. The check
enumerates those ways for the 22-clause formulas (E = 1).

Appendix B is used only to make the finite check complete. Lemma 4.3 is
proved for all M in Section 4.
