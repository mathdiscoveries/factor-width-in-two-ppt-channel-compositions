/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.PSDCone
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Sequences

/-! # The cone `supportCone 𝒮` and its supporting functionals

For a family `𝒮` of sets of indices, this file shows that `supportCone 𝒮` contains `0` and the
matrices `x xᵀ` with support in `𝒮`, and is closed under sums and nonnegative multiples; that
`Tr(W Z) ≥ 0` on the cone is the same as `xᵀ W x ≥ 0` for every real `x` with support in `𝒮`;
and, when `𝒮` is closed under subsets and contains every subset of a pair:

* a symmetric `W` with `Tr(W Z) ≥ 0` on the cone has nonnegative diagonal, and it is zero when
  its diagonal is zero;
* (`exists_limit_functional`) for the limit `X` of a convergent sequence of symmetric matrices
  outside the cone there is a nonzero symmetric `W` with `Tr(W Z) ≥ 0` on the cone and
  `Tr(W X) ≤ 0`, so `Tr(W X) = 0` when `X` is in the cone;
* (`exists_add_smul_one_mem`) for every symmetric `V` some `V + c I` with `c ≥ 0` is in the cone.

These are the facts about the cone `𝒦` used in Section 2.8 of the written proof. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.Boundary

open Matrix Filter Topology

variable {ι : Type*}

/-- The empty sum; needed for the cone properties of `𝒦` in Section 2.8 of the written proof. -/
theorem zero_mem_supportCone (𝒮 : Set (Set ι)) : (0 : Matrix ι ι ℝ) ∈ supportCone 𝒮 :=
  ⟨0, Fin.elim0, fun s => s.elim0, by simp⟩

/-- Section 2.8 and the proof of Lemma 2.8 of the written proof (`z zᵀ ∈ 𝒦`). -/
theorem vecMulVec_mem_supportCone {𝒮 : Set (Set ι)} {x : ι → ℝ} (hx : {i | x i ≠ 0} ∈ 𝒮) :
    vecMulVec x x ∈ supportCone 𝒮 :=
  ⟨1, fun _ => x, fun _ => hx, by simp⟩

/-- Section 2.8 of the written proof (`𝒦` is a convex cone). -/
theorem add_mem_supportCone {𝒮 : Set (Set ι)} {X Y : Matrix ι ι ℝ} (hX : X ∈ supportCone 𝒮)
    (hY : Y ∈ supportCone 𝒮) : X + Y ∈ supportCone 𝒮 := by
  obtain ⟨r, v, hv, rfl⟩ := hX
  obtain ⟨s, w, hw, rfl⟩ := hY
  refine ⟨r + s, Fin.append v w, fun k => ?_, ?_⟩
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp [hv, hw]
  · rw [Fin.sum_univ_add]; simp

/-- Section 2.8 of the written proof (`𝒦` is a convex cone). -/
theorem smul_mem_supportCone {𝒮 : Set (Set ι)} {X : Matrix ι ι ℝ} (hX : X ∈ supportCone 𝒮)
    {c : ℝ} (hc : 0 ≤ c) : c • X ∈ supportCone 𝒮 := by
  rcases hc.eq_or_lt with rfl | hc
  · simpa using zero_mem_supportCone 𝒮
  obtain ⟨r, v, hv, rfl⟩ := hX
  refine ⟨r, fun s => Real.sqrt c • v s, fun s => ?_, ?_⟩
  · have : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
    simpa [this] using hv s
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ext i j
    have := Real.mul_self_sqrt hc.le
    simp only [vecMulVec_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (-(v s i * v s j)) * this

/-- Needed to pass between the pairing `Tr(W Z)` and quadratic forms in Section 2.8 and
Lemma 2.8 of the written proof. -/
theorem trace_mul_vecMulVec [Fintype ι] (W : Matrix ι ι ℝ) (x : ι → ℝ) :
    (W * vecMulVec x x).trace = x ⬝ᵥ W *ᵥ x := by
  simp only [trace, diag, mul_apply, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Section 2.8 of the written proof, the step `Tr(H̃ Z) ≥ 0` on `𝒦`. -/
theorem trace_nonneg_of_mem [Fintype ι] {𝒮 : Set (Set ι)} {W : Matrix ι ι ℝ}
    (hW : ∀ x : ι → ℝ, {i | x i ≠ 0} ∈ 𝒮 → 0 ≤ x ⬝ᵥ W *ᵥ x) {Z : Matrix ι ι ℝ}
    (hZ : Z ∈ supportCone 𝒮) : 0 ≤ (W * Z).trace := by
  obtain ⟨r, v, hv, rfl⟩ := hZ
  rw [Matrix.mul_sum, trace_sum]
  exact Finset.sum_nonneg fun s _ => (trace_mul_vecMulVec W (v s)) ▸ hW _ (hv s)

/-- Proof of Lemma 2.8 of the written proof, the step `zᵀ W₀ z ≥ 0` for real `z`. -/
theorem quad_nonneg_of_trace [Fintype ι] {𝒮 : Set (Set ι)} {W : Matrix ι ι ℝ}
    (hW : ∀ Z ∈ supportCone 𝒮, 0 ≤ (W * Z).trace) {x : ι → ℝ} (hx : {i | x i ≠ 0} ∈ 𝒮) :
    0 ≤ x ⬝ᵥ W *ᵥ x :=
  trace_mul_vecMulVec W x ▸ hW _ (vecMulVec_mem_supportCone hx)

/-- Needed for the singletons and pairs in the proof of Lemma 2.8 of the written proof. -/
theorem quad_single_add [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) (u v : ι) (t : ℝ) :
    (Pi.single u 1 + t • Pi.single v 1) ⬝ᵥ W *ᵥ (Pi.single u 1 + t • Pi.single v 1) =
      W u u + t * (W u v + W v u) + t ^ 2 * W v v := by
  simp [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct]
  ring

/-- Needed for the singletons and pairs in the proof of Lemma 2.8 of the written proof. -/
theorem support_single_add_subset [DecidableEq ι] (u v : ι) (t : ℝ) :
    {i | (Pi.single u 1 + t • Pi.single v 1 : ι → ℝ) i ≠ 0} ⊆ {u, v} := by
  intro i hi
  by_contra h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
  simp [Pi.single_apply, h.1, h.2] at hi

/-- Proof of Lemma 2.8 of the written proof, the step on singletons (nonnegative diagonal). -/
theorem diag_nonneg_of_trace [Fintype ι] [DecidableEq ι] {𝒮 : Set (Set ι)}
    (hpair : ∀ u v : ι, ∀ T ⊆ ({u, v} : Set ι), T ∈ 𝒮)
    {W : Matrix ι ι ℝ} (hW : ∀ Z ∈ supportCone 𝒮, 0 ≤ (W * Z).trace) (u : ι) : 0 ≤ W u u := by
  have := quad_nonneg_of_trace hW (hpair u u _ (support_single_add_subset u u 0))
  rw [quad_single_add] at this
  simpa using this

/-- Proof of Lemma 2.8 of the written proof, the step "if its diagonal were zero, `W₀` would be
zero" (from the `2 × 2` principal submatrices). -/
theorem eq_zero_of_trace [Fintype ι] [DecidableEq ι] {𝒮 : Set (Set ι)}
    (hpair : ∀ u v : ι, ∀ T ⊆ ({u, v} : Set ι), T ∈ 𝒮)
    {W : Matrix ι ι ℝ} (hWs : Wᵀ = W) (hW : ∀ Z ∈ supportCone 𝒮, 0 ≤ (W * Z).trace)
    (hd : ∀ u, W u u = 0) : W = 0 := by
  ext u v
  have hvu : W v u = W u v := by rw [← transpose_apply W u v, hWs]
  have := quad_nonneg_of_trace hW (hpair u v _ (support_single_add_subset u v (-W u v)))
  rw [quad_single_add, hd, hd, hvu] at this
  simp only [Matrix.zero_apply]
  nlinarith [sq_nonneg (W u v)]

/-- Proof of Lemma 2.8 of the written proof, the limit point `W₀` of the normalized separating
matrices `W_r`. The normalization uses the sup norm of the entries in place of the Frobenius
norm. -/
theorem exists_limit_functional [Fintype ι] [DecidableEq ι] {𝒮 : Set (Set ι)}
    (h𝒮 : ∀ S ∈ 𝒮, ∀ T ⊆ S, T ∈ 𝒮) (X : ℕ → Matrix ι ι ℝ) (Xl : Matrix ι ι ℝ)
    (hX : Tendsto X atTop (𝓝 Xl)) (hXs : ∀ n, (X n)ᵀ = X n) (hout : ∀ n, X n ∉ supportCone 𝒮) :
    ∃ W : Matrix ι ι ℝ, Wᵀ = W ∧ W ≠ 0 ∧ (∀ Z ∈ supportCone 𝒮, 0 ≤ (W * Z).trace) ∧
      (W * Xl).trace ≤ 0 := by
  choose W hWs hWK hWX using fun n => exists_separating 𝒮 h𝒮 (X n) (hXs n) (hout n)
  have hcont2 :
      Continuous fun p : (ι → ι → ℝ) × Matrix ι ι ℝ => (Matrix.of p.1 * p.2).trace := by
    simp only [trace, diag, mul_apply, of_apply]
    fun_prop
  have hcont : ∀ Z : Matrix ι ι ℝ, Continuous fun g : ι → ι → ℝ => (Matrix.of g * Z).trace :=
    fun Z => hcont2.comp (continuous_id.prodMk continuous_const)
  set K : Set (ι → ι → ℝ) := Metric.sphere 0 1 ∩ ((⋂ i, ⋂ j, {g | g i j = g j i}) ∩
    ⋂ Z ∈ supportCone 𝒮, {g | 0 ≤ (Matrix.of g * Z).trace}) with hKdef
  have hK : IsCompact K := by
    refine (isCompact_sphere 0 1).inter_right (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (by fun_prop)
        (by fun_prop)
    · exact isClosed_biInter fun Z _ => isClosed_le continuous_const (hcont Z)
  have hW0 : ∀ n, W n ≠ 0 := by
    intro n h
    have := hWX n
    simp [h] at this
  have hnorm : ∀ n, 0 < ‖Matrix.of.symm (W n)‖ := fun n =>
    norm_pos_iff.2 fun h => hW0 n (by ext i j; exact congrFun (congrFun h i) j)
  obtain ⟨g, hgdef⟩ : ∃ g : ℕ → ι → ι → ℝ,
      g = fun n => ‖Matrix.of.symm (W n)‖⁻¹ • Matrix.of.symm (W n) := ⟨_, rfl⟩
  have hg : ∀ n, Matrix.of (g n) = ‖Matrix.of.symm (W n)‖⁻¹ • W n := fun n => by
    rw [hgdef]; rfl
  have htr : ∀ n Z,
      (Matrix.of (g n) * Z).trace = ‖Matrix.of.symm (W n)‖⁻¹ * (W n * Z).trace := by
    intro n Z
    rw [hg, Matrix.smul_mul, trace_smul, smul_eq_mul]
  have hgK : ∀ n, g n ∈ K := by
    intro n
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, hgdef, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (hnorm n).ne']
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      intro i j
      have : W n i j = W n j i := by rw [← transpose_apply (W n) j i, hWs n]
      simp [hgdef, this]
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      intro Z hZ
      rw [htr]
      exact mul_nonneg (inv_nonneg.2 (hnorm n).le) (hWK n Z hZ)
  obtain ⟨gl, hglK, φ, hφ, hlim⟩ := hK.tendsto_subseq hgK
  obtain ⟨hgl1, hgl2, hgl3⟩ := hglK
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hgl2 hgl3
  refine ⟨Matrix.of gl, ?_, ?_, hgl3, ?_⟩
  · ext i j
    simp [hgl2 j i]
  · intro h
    have : gl = 0 := by simpa using congrArg Matrix.of.symm h
    rw [this, mem_sphere_zero_iff_norm, norm_zero] at hgl1
    exact zero_ne_one hgl1
  · have h1 : Tendsto (fun k => (g (φ k), X (φ k))) atTop (𝓝 (gl, Xl)) :=
      hlim.prodMk_nhds (hX.comp hφ.tendsto_atTop)
    have hT := (hcont2.tendsto (gl, Xl)).comp h1
    refine le_of_tendsto' hT fun k => ?_
    show (Matrix.of (g (φ k)) * X (φ k)).trace ≤ 0
    rw [htr]
    exact (mul_neg_of_pos_of_neg (inv_pos.2 (hnorm _)) (hWX _)).le


/-- Section 2.8 of the written proof (`𝒦` is a convex cone). -/
theorem sum_mem_supportCone {𝒮 : Set (Set ι)} {κ : Type*} (s : Finset κ)
    (f : κ → Matrix ι ι ℝ) (hf : ∀ k ∈ s, f k ∈ supportCone 𝒮) :
    ∑ k ∈ s, f k ∈ supportCone 𝒮 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_supportCone 𝒮
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact add_mem_supportCone (hf k (Finset.mem_insert_self k s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Proof of Lemma 2.8 of the written proof, the step `I ∈ 𝒦`. -/
theorem one_mem_supportCone [Fintype ι] [DecidableEq ι] {𝒮 : Set (Set ι)}
    (hpair : ∀ u v : ι, ∀ T ⊆ ({u, v} : Set ι), T ∈ 𝒮) :
    (1 : Matrix ι ι ℝ) ∈ supportCone 𝒮 := by
  have h1 : (1 : Matrix ι ι ℝ) =
      ∑ u, vecMulVec (Pi.single u (1 : ℝ)) (Pi.single u (1 : ℝ)) := by
    ext i j
    simp [Matrix.sum_apply, vecMulVec_apply, Pi.single_apply, one_apply]
  rw [h1]
  refine sum_mem_supportCone _ _ fun u _ => vecMulVec_mem_supportCone ?_
  refine hpair u u _ fun i hi => ?_
  by_contra h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at h
  simp [Pi.single_apply, h] at hi

/-- Section 2.8 of the written proof, the remark that `V + a I ∈ 𝒦` for large `a`, used for the
nonemptiness of the set `𝒜` in Lemma 2.8. Replaced: instead of the explicit decomposition of the
written proof, the limit argument of Lemma 2.8 (applied to `V/(n+1) + I`) shows nonemptiness. -/
theorem exists_add_smul_one_mem [Fintype ι] [DecidableEq ι] {𝒮 : Set (Set ι)}
    (h𝒮 : ∀ S ∈ 𝒮, ∀ T ⊆ S, T ∈ 𝒮) (hpair : ∀ u v : ι, ∀ T ⊆ ({u, v} : Set ι), T ∈ 𝒮)
    (V : Matrix ι ι ℝ) (hVs : Vᵀ = V) :
    ∃ c : ℝ, 0 ≤ c ∧ V + c • (1 : Matrix ι ι ℝ) ∈ supportCone 𝒮 := by
  by_contra hne
  simp only [not_exists, not_and] at hne
  set X : ℕ → Matrix ι ι ℝ := fun n => (1 / ((n : ℝ) + 1)) • V + 1 with hXdef
  have hX : Tendsto X atTop (𝓝 1) := by
    have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const V).add_const
      (1 : Matrix ι ι ℝ)
    rw [hXdef]
    simpa using this
  have hXs : ∀ n, (X n)ᵀ = X n := fun n => by
    simp [hXdef, transpose_add, transpose_smul, hVs]
  have hout : ∀ n, X n ∉ supportCone 𝒮 := by
    intro n hn
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have := smul_mem_supportCone hn hpos.le
    have heq : ((n : ℝ) + 1) • X n = V + ((n : ℝ) + 1) • (1 : Matrix ι ι ℝ) := by
      rw [hXdef, smul_add, smul_smul, mul_one_div_cancel hpos.ne', one_smul]
    rw [heq] at this
    exact hne _ hpos.le this
  obtain ⟨W, hWs, hW0, hWK, hW1⟩ := exists_limit_functional h𝒮 X 1 hX hXs hout
  have hd : ∀ u, W u u = 0 := by
    have hsum : ∑ u, W u u = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun u _ => diag_nonneg_of_trace hpair hWK u)
      simpa [trace] using hW1
    intro u
    exact (Finset.sum_eq_zero_iff_of_nonneg fun u _ => diag_nonneg_of_trace hpair hWK u).1 hsum
      u (Finset.mem_univ u)
  exact hW0 (eq_zero_of_trace hpair hWs hWK hd)

end FactorWidthTwoPptChannelCompositions.Boundary
