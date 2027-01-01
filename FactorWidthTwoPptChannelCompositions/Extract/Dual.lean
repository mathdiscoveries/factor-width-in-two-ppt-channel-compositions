/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Encoding.Extract
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.LinearCombination

/-! # The dual functional

Corollary 3.5 of the written proof. A set of main coordinates is `k`-allowed (`KAllowed`) if
either it meets at most one block and every block part is admissible, or it meets between `2`
and `k` blocks, at most one block part contains a coordinate other than `p`, and every block
part together with `p` is admissible. `encCone S n k` is the cone of finite sums of `v vᵀ` with
real `v` supported on `k`-allowed sets. For a real `n × n` matrix `T`, `dualL S n T` has the
blocks `T_ab w wᵀ` (`a ≠ b`) and `T_aa W` (`a = b`), with `w = W e_p`.

* (a) if `1 ≤ k` and `vᵀ T v ≥ 0` for all real `v` with at most `k` nonzero entries, then
  `Re (z* 𝓛_T z) ≥ 0` for complex `z` with `k`-allowed support (`re_quad_dualL_nonneg`), and
  `Tr (𝓛_T Z) ≥ 0` for `Z ∈ encCone S n k` (`trace_dualL_mul_nonneg`);
* (b) `Tr (𝓛_T V_main) = γ Tr (T X̄)` when `α' = α` (`trace_dualL_mul_vMain`);
* if `1 ≤ k`, `γ > 0`, `X̄` is symmetric and `V_main ∈ encCone S n k` (with `α' = α`), then
  `X̄ ∈ FW_k` (`mem_FW_of_vMain_mem_encCone`);
* if `γ ≥ 0` and `X̄ ∈ FW_r`, then `V_main ∈ encCone S n r` (`vMain_mem_encCone`), hence
  `V_main ∈ encCone S n (max r m)` (`vMain_mem_encCone_max`). -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions
namespace Extract

open Matrix

/-! ## Cones with prescribed supports -/

section Cone

variable {ι : Type*}

/-- Closure of `supportCone` under the steps of Corollary 3.5. -/
theorem supportCone_zero_mem (𝒮 : Set (Set ι)) : (0 : Matrix ι ι ℝ) ∈ supportCone 𝒮 :=
  ⟨0, Fin.elim0, fun s => Fin.elim0 s, by simp⟩

/-- Closure of `supportCone` under the steps of Corollary 3.5. -/
theorem supportCone_vecMulVec_mem {𝒮 : Set (Set ι)} (v : ι → ℝ) (hv : {i | v i ≠ 0} ∈ 𝒮) :
    vecMulVec v v ∈ supportCone 𝒮 :=
  ⟨1, fun _ => v, fun _ => hv, by simp⟩

/-- Closure of `supportCone` under the steps of Corollary 3.5. -/
theorem supportCone_add_mem {𝒮 : Set (Set ι)} {X Y : Matrix ι ι ℝ} (hX : X ∈ supportCone 𝒮)
    (hY : Y ∈ supportCone 𝒮) : X + Y ∈ supportCone 𝒮 := by
  obtain ⟨r₁, v₁, hv₁, rfl⟩ := hX
  obtain ⟨r₂, v₂, hv₂, rfl⟩ := hY
  refine ⟨r₁ + r₂, Fin.append v₁ v₂, fun s => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) s
    · simpa [Fin.append_left] using hv₁ i
    · simpa [Fin.append_right] using hv₂ j
  · rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]

/-- Closure of `supportCone` under the steps of Corollary 3.5. -/
theorem supportCone_sum_mem {𝒮 : Set (Set ι)} {β : Type*} (s : Finset β)
    (X : β → Matrix ι ι ℝ) (hX : ∀ b ∈ s, X b ∈ supportCone 𝒮) :
    ∑ b ∈ s, X b ∈ supportCone 𝒮 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using supportCone_zero_mem 𝒮
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact supportCone_add_mem (hX b (Finset.mem_insert_self _ _))
      (ih fun c hc => hX c (Finset.mem_insert_of_mem hc))

/-- Monotonicity of `supportCone` in the family, for `encCone S n k ⊆ encCone S n k'`. -/
theorem supportCone_mono {𝒮 𝒯 : Set (Set ι)} (h : 𝒮 ⊆ 𝒯) : supportCone 𝒮 ⊆ supportCone 𝒯 := by
  rintro X ⟨r, v, hv, rfl⟩
  exact ⟨r, v, fun s => h (hv s), rfl⟩

/-- `Tr (A v vᵀ) = vᵀ A v`, used for traces against `supportCone` in Corollary 3.5. -/
theorem trace_mul_vecMulVec [Fintype ι] (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    (A * vecMulVec v v).trace = v ⬝ᵥ A *ᵥ v := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct,
    mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The complex step of Lemma 1.1(c) of the written proof. -/
theorem re_star_dot_mulVec_nonneg_of_sparse [Fintype ι] {k : ℕ} (T : Matrix ι ι ℝ)
    (hT : ∀ v : ι → ℝ, (Finset.univ.filter fun i => v i ≠ 0).card ≤ k → 0 ≤ v ⬝ᵥ T *ᵥ v)
    (b : ι → ℂ) (hb : (Finset.univ.filter fun i => b i ≠ 0).card ≤ k) :
    0 ≤ (star b ⬝ᵥ (T.map ((↑) : ℝ → ℂ)) *ᵥ b).re := by
  set u : ι → ℝ := fun i => (b i).re
  set w : ι → ℝ := fun i => (b i).im
  have hsub : ∀ f : ι → ℝ, (∀ i, f i ≠ 0 → b i ≠ 0) →
      (Finset.univ.filter fun i => f i ≠ 0).card ≤ k := by
    intro f hf
    refine le_trans (Finset.card_le_card fun i hi => ?_) hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hf i hi
  have hu := hT u (hsub u fun i hi h => hi (by simp [u, h]))
  have hw := hT w (hsub w fun i hi h => hi (by simp [w, h]))
  have e : (star b ⬝ᵥ (T.map ((↑) : ℝ → ℂ)) *ᵥ b).re = u ⬝ᵥ T *ᵥ u + w ⬝ᵥ T *ᵥ w := by
    simp only [dotProduct, mulVec, Matrix.map_apply, Complex.re_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, u, w]
    ring
  rw [e]; linarith

end Cone

/-! ## `k`-allowed sets and the functional `𝓛_T` -/

/-- The block part `{i | (a, i) ∈ A}` of a set `A` of main coordinates in block `a`. -/
def blockPart {n m : ℕ} (A : Set (Fin n × Fin m)) (a : Fin n) : Set (Fin m) := {i | (a, i) ∈ A}

/-- The blocks `{a | ∃ i, (a, i) ∈ A}` visited by a set `A` of main coordinates. -/
def visitedBlocks {n m : ℕ} (A : Set (Fin n × Fin m)) : Set (Fin n) := {a | ∃ i, (a, i) ∈ A}

/-- A set `A` of main coordinates is `k`-allowed (Section 3.5) if either (i) all its elements lie
in one block and every block part of `A` is admissible, or (ii) it visits at least `2` and at most
`k` blocks, at most one block part contains a coordinate other than `p`, and every block part
together with `p` is admissible. -/
def KAllowed (S : Seed) (n k : ℕ) (A : Set (Fin n × Fin S.m)) : Prop :=
  ((∀ x ∈ A, ∀ y ∈ A, x.1 = y.1) ∧ ∀ a, Admissible S.h (blockPart A a)) ∨
    (2 ≤ (visitedBlocks A).ncard ∧ (visitedBlocks A).ncard ≤ k ∧
      (∀ a b, (∃ i, i ≠ S.p ∧ (a, i) ∈ A) → (∃ j, j ≠ S.p ∧ (b, j) ∈ A) → a = b) ∧
      ∀ a, Admissible S.h (insert S.p (blockPart A a)))

/-- The cone `𝒦^enc_k` of Section 3.5: finite sums of `v vᵀ` with real `v` whose set of nonzero
coordinates is `k`-allowed. -/
def encCone (S : Seed) (n k : ℕ) : Set (Matrix (Fin n × Fin S.m) (Fin n × Fin S.m) ℝ) :=
  supportCone {A | KAllowed S n k A}

/-- The matrix `𝓛_T` of Corollary 3.5 on the main coordinates: its `(a, b)` block is
`T_ab w wᵀ` for `a ≠ b` and `T_aa W` for `a = b`, where `w = W e_p` (so `w_i = W_ip`). -/
noncomputable def dualL (S : Seed) (n : ℕ) (T : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin S.m) (Fin n × Fin S.m) ℝ :=
  Matrix.of fun x y => if x.1 = y.1 then T x.1 x.1 * S.W x.2 y.2
    else T x.1 y.1 * (S.W x.2 S.p * S.W y.2 S.p)

/-- `encCone S n k ⊆ encCone S n k'` for `k ≤ k'`, used for the converse in Corollary 3.5. -/
theorem encCone_mono (S : Seed) (n : ℕ) {k k' : ℕ} (hkk : k ≤ k') :
    encCone S n k ⊆ encCone S n k' := by
  refine supportCone_mono fun A hA => ?_
  rcases hA with hA | ⟨h1, h2, h3, h4⟩
  · exact Or.inl hA
  · exact Or.inr ⟨h1, h2.trans hkk, h3, h4⟩

/-- The expansion `z* 𝓛_T z = ∑_{a ≠ b} T_ab conj(b_a) b_b + ∑_a T_aa z_a* W z_a` with
`b_a = wᵀ z_a`, in the proof of Corollary 3.5(a). -/
theorem quad_dualL (S : Seed) (n : ℕ) (T : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin n × Fin S.m → ℂ) :
    star z ⬝ᵥ ((dualL S n T).map ((↑) : ℝ → ℂ)) *ᵥ z =
      ∑ a, ∑ b, (if a = b then (T a a : ℂ) *
          (star (fun i => z (a, i)) ⬝ᵥ ((S.W.map ((↑) : ℝ → ℂ)) *ᵥ fun i => z (a, i)))
        else (T a b : ℂ) * (star (∑ i, (S.W i S.p : ℂ) * z (a, i)) *
          ∑ j, (S.W j S.p : ℂ) * z (b, j))) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, Matrix.map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a = b
  · subst hab
    simp only [dualL, Matrix.of_apply, ↓reduceIte, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  · simp only [dualL, Matrix.of_apply, hab, ↓reduceIte, star_sum, star_mul', Pi.star_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : star (S.W i S.p : ℂ) = (S.W i S.p : ℂ) := Complex.conj_ofReal _
    rw [this]
    push_cast; ring

/-- A sum with one distinguished term, in the proof of Corollary 3.5(a). -/
theorem sum_ite_eq_add {n : ℕ} (a : Fin n) (X : ℂ) (Y : Fin n → ℂ) :
    ∑ b, (if a = b then X else Y b) = ∑ b, Y b + (X - Y a) := by
  have : ∀ b, (if a = b then X else Y b) = Y b + (if a = b then X - Y a else 0) := by
    intro b; split_ifs with h
    · subst h; ring
    · ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Corollary 3.5(a) of the written proof, for complex vectors. -/
theorem re_quad_dualL_nonneg (S : Seed) {n k : ℕ} (hk : 1 ≤ k) (T : Matrix (Fin n) (Fin n) ℝ)
    (hT : ∀ v : Fin n → ℝ, (Finset.univ.filter fun i => v i ≠ 0).card ≤ k → 0 ≤ v ⬝ᵥ T *ᵥ v)
    (z : Fin n × Fin S.m → ℂ) (hz : KAllowed S n k {x | z x ≠ 0}) :
    0 ≤ (star z ⬝ᵥ ((dualL S n T).map ((↑) : ℝ → ℂ)) *ᵥ z).re := by
  classical
  set W' : Matrix (Fin S.m) (Fin S.m) ℂ := S.W.map ((↑) : ℝ → ℂ) with hW'
  set β : Fin n → ℂ := fun a => ∑ i, (S.W i S.p : ℂ) * z (a, i) with hβ
  have hTaa : ∀ a, 0 ≤ T a a := by
    intro a
    have := hT (Pi.single a 1) (by
      refine le_trans (Finset.card_le_card (t := {a}) fun i hi => ?_) (by simpa using hk)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra h
      exact hi (by simp [Finset.mem_singleton.not.1 h]))
    simpa [dotProduct, mulVec, Pi.single_apply] using this
  have hβW : ∀ a, β a = (W' *ᵥ fun i => z (a, i)) S.p := by
    intro a
    rw [mulVec_map_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [S.W_symm]
  rw [quad_dualL]
  rcases hz with ⟨hone, hadm⟩ | ⟨_, hcard, _, hadm4⟩
  · -- case (i): one block
    by_cases hz0 : ∃ x, z x ≠ 0
    · obtain ⟨x₀, hx₀⟩ := hz0
      have hzero : ∀ b, b ≠ x₀.1 → ∀ i, z (b, i) = 0 := by
        intro b hb i
        by_contra h
        exact hb (hone (b, i) h x₀ hx₀)
      have hβ0 : ∀ b, b ≠ x₀.1 → β b = 0 := by
        intro b hb; simp [hβ, hzero b hb]
      rw [Finset.sum_eq_single x₀.1, Finset.sum_eq_single x₀.1]
      · simp only [↓reduceIte]
        rw [Complex.re_ofReal_mul]
        exact mul_nonneg (hTaa _) (S.W1 _ (hadm x₀.1))
      · intro b _ hb
        rw [ite_eq_right (Ne.symm hb)]
        change (T x₀.1 b : ℂ) * (star (β x₀.1) * β b) = 0
        rw [hβ0 b hb, mul_zero, mul_zero]
      · simp
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => ?_
        split_ifs with hab
        · subst hab
          have : (fun i => z (a, i)) = 0 := funext fun i => hzero a ha i
          rw [this]; simp
        · change (T a b : ℂ) * (star (β a) * β b) = 0
          rw [hβ0 a ha, star_zero, zero_mul, mul_zero]
      · simp
    · push Not at hz0
      have : z = 0 := funext hz0
      subst this
      simp [dotProduct]
  · -- case (ii): between `2` and `k` blocks
    simp only [sum_ite_eq_add, Finset.sum_add_distrib, Complex.add_re, Complex.re_sum]
    have hbsupp : (Finset.univ.filter fun a => β a ≠ 0).card ≤ k := by
      refine le_trans ?_ hcard
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun a ha => ?_) (Set.toFinite _)
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
      by_contra h
      apply ha
      simp only [visitedBlocks, Set.mem_ofPred_eq, not_exists, not_not] at h
      simp [hβ, h]
    have h1 := re_star_dot_mulVec_nonneg_of_sparse T hT β hbsupp
    have e1 : star β ⬝ᵥ (T.map ((↑) : ℝ → ℂ)) *ᵥ β =
        ∑ a, ∑ b, (T a b : ℂ) * (star (β a) * β b) := by
      simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum, Pi.star_apply]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [e1] at h1
    simp only [Complex.re_sum] at h1
    refine add_nonneg h1 (Finset.sum_nonneg fun a _ => ?_)
    have hW4 := S.W4 (fun i => z (a, i)) (hadm4 a)
    rw [← hβW] at hW4
    have hnorm : star (β a) * β a = ((‖β a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj']; push_cast; rfl
    change 0 ≤ ((T a a : ℂ) * (star (fun i => z (a, i)) ⬝ᵥ (W' *ᵥ fun i => z (a, i))) -
      (T a a : ℂ) * (star (β a) * β a)).re
    rw [hnorm, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
    have := mul_le_mul_of_nonneg_left hW4 (hTaa a)
    linarith

/-- Corollary 3.5(a) of the written proof, on the cone `𝒦^enc_k`. -/
theorem trace_dualL_mul_nonneg (S : Seed) {n k : ℕ} (hk : 1 ≤ k)
    (T : Matrix (Fin n) (Fin n) ℝ)
    (hT : ∀ v : Fin n → ℝ, (Finset.univ.filter fun i => v i ≠ 0).card ≤ k → 0 ≤ v ⬝ᵥ T *ᵥ v)
    {Z : Matrix (Fin n × Fin S.m) (Fin n × Fin S.m) ℝ} (hZ : Z ∈ encCone S n k) :
    0 ≤ (dualL S n T * Z).trace := by
  obtain ⟨r, v, hv, rfl⟩ := hZ
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_nonneg fun s _ => ?_
  rw [trace_mul_vecMulVec]
  have hsupp : {x | ((v s x : ℝ) : ℂ) ≠ 0} = {x | v s x ≠ 0} := by
    ext x; simp
  have h := re_quad_dualL_nonneg S hk T hT (fun x => (v s x : ℂ)) (by rw [hsupp]; exact hv s)
  have e : star (fun x => (v s x : ℂ)) ⬝ᵥ ((dualL S n T).map ((↑) : ℝ → ℂ)) *ᵥ
      (fun x => (v s x : ℂ)) = ((v s ⬝ᵥ dualL S n T *ᵥ v s : ℝ) : ℂ) := by
    simp only [dotProduct, mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def,
      Complex.conj_ofReal]
    push_cast; rfl
  rw [e, Complex.ofReal_re] at h
  exact h

/-- Corollary 3.5(b) of the written proof. -/
theorem trace_dualL_mul_vMain (S : Seed) (n : ℕ) (T Xb : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) :
    (dualL S n T * vMain S n Xb S.α γ).trace = γ * (T * Xb).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a = b
  · subst hab
    have h := sum_W_vMain_diag S n Xb S.α γ a
    rw [sub_self, zero_mul, zero_add] at h
    calc ∑ i, ∑ j, dualL S n T (a, i) (a, j) * vMain S n Xb S.α γ (a, j) (a, i)
        = T a a * ∑ i, ∑ j, S.W i j * vMain S n Xb S.α γ (a, j) (a, i) := by
          simp only [dualL, Matrix.of_apply, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = γ * (T a a * Xb a a) := by rw [h]; ring
  · simp [dualL, vMain, hab, Ne.symm hab, ite_and, S.W3.1]
    ring

/-- The consequence in Corollary 3.5 of the written proof: `V_main ∈ 𝒦^enc_k` (with `α' = α`)
forces `X̄ ∈ FW_k`. -/
theorem mem_FW_of_vMain_mem_encCone (S : Seed) {n k : ℕ} (hk : 1 ≤ k)
    (Xb : Matrix (Fin n) (Fin n) ℝ) (hXs : Xbᵀ = Xb) {γ : ℝ} (hγ : 0 < γ)
    (h : vMain S n Xb S.α γ ∈ encCone S n k) : Xb ∈ FW n k := by
  classical
  by_contra hX
  rw [FW_eq_GFW, GFW_eq_supportCone] at hX
  obtain ⟨T, -, hTZ, hTX⟩ := exists_separating {A : Set (Fin n) | A.ncard ≤ k}
    (fun A hA B hB => (Set.ncard_le_ncard hB (Set.toFinite A)).trans hA) Xb hXs hX
  have hT : ∀ v : Fin n → ℝ, (Finset.univ.filter fun i => v i ≠ 0).card ≤ k →
      0 ≤ v ⬝ᵥ T *ᵥ v := by
    intro v hv
    have hset : {i | v i ≠ 0} = ↑(Finset.univ.filter fun i => v i ≠ 0) := by ext; simp
    have := hTZ (vecMulVec v v) (supportCone_vecMulVec_mem v (by
      show {i | v i ≠ 0}.ncard ≤ k
      rw [hset, Set.ncard_coe_finset]; exact hv))
    rwa [trace_mul_vecMulVec] at this
  have h1 := trace_dualL_mul_nonneg S hk T hT h
  rw [trace_dualL_mul_vMain] at h1
  nlinarith

/-- The converse in Corollary 3.5 of the written proof (Lemma 3.2(b) decomposition). -/
theorem vMain_mem_encCone (S : Seed) {n r : ℕ} (Xb : Matrix (Fin n) (Fin n) ℝ)
    (hX : Xb ∈ FW n r) {γ : ℝ} (hγ : 0 ≤ γ) : vMain S n Xb S.α γ ∈ encCone S n r := by
  classical
  obtain ⟨R, z, hz, hQ⟩ := S.Q_mem
  rw [FW_eq_GFW] at hX
  obtain ⟨r', v, hv, hXv⟩ := hX
  set Zb : Fin n → Fin R → Fin n × Fin S.m → ℝ :=
    fun a ρ x => if x.1 = a then z ρ x.2 else 0 with hZb
  set U : Fin r' → Fin n × Fin S.m → ℝ :=
    fun s x => if x.2 = S.p then Real.sqrt γ * v s x.1 else 0 with hU
  have hdecomp : vMain S n Xb S.α γ =
      (∑ a, ∑ ρ, vecMulVec (Zb a ρ) (Zb a ρ)) + ∑ s, vecMulVec (U s) (U s) := by
    ext x y
    have h1 : (seedV S.E S.δ + S.α • (1 : Matrix (Fin S.m) (Fin S.m) ℝ)) x.2 y.2 =
        ∑ ρ, z ρ x.2 * z ρ y.2 := by
      rw [hQ]; simp [Matrix.sum_apply, vecMulVec_apply]
    have h2 : Xb x.1 y.1 = ∑ s, v s x.1 * v s y.1 := by
      rw [hXv]; simp [Matrix.sum_apply, vecMulVec_apply]
    rw [show vMain S n Xb S.α γ x y =
      (if x.1 = y.1 then (seedV S.E S.δ + S.α • (1 : Matrix (Fin S.m) (Fin S.m) ℝ)) x.2 y.2
        else 0) + (if x.2 = S.p ∧ y.2 = S.p then γ * Xb x.1 y.1 else 0) from rfl, h1, h2]
    simp only [Matrix.add_apply, Matrix.sum_apply, vecMulVec_apply]
    congr 1
    · by_cases hxy : x.1 = y.1
      · rw [ite_eq_left hxy, Finset.sum_eq_single x.1]
        · simp [hZb, hxy]
        · intro b _ hb
          refine Finset.sum_eq_zero fun ρ _ => ?_
          simp [hZb, Ne.symm hb]
        · simp
      · rw [ite_eq_right hxy]
        refine (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun ρ _ => ?_).symm
        by_cases hxa : x.1 = a
        · have hya : y.1 ≠ a := fun h => hxy (hxa.trans h.symm)
          simp [hZb, hya]
        · simp [hZb, hxa]
    · have hs : Real.sqrt γ * Real.sqrt γ = γ := Real.mul_self_sqrt hγ
      by_cases hx : x.2 = S.p
      · by_cases hy : y.2 = S.p
        · simp only [hU, hx, hy, and_self, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          linear_combination (v s x.1 * v s y.1) * hs.symm
        · simp [hU, hy]
      · simp [hU, hx]
  rw [hdecomp]
  refine supportCone_add_mem (supportCone_sum_mem _ _ fun a _ =>
    supportCone_sum_mem _ _ fun ρ _ => supportCone_vecMulVec_mem _ ?_)
    (supportCone_sum_mem _ _ fun s _ => supportCone_vecMulVec_mem _ ?_)
  · -- a piece of `Q` placed in block `a`: case (i)
    have hxa : ∀ x, Zb a ρ x ≠ 0 → x.1 = a := by
      intro x hx; by_contra h; exact hx (by simp [hZb, h])
    refine Or.inl ⟨fun x hx y hy => (hxa x hx).trans (hxa y hy).symm, fun b => ?_⟩
    refine admissible_mono (hz ρ) fun i hi => ?_
    simp only [blockPart, Set.mem_ofPred_eq] at hi ⊢
    intro h0
    apply hi
    simp [hZb, h0]
  · -- `√γ v` placed on the `p` coordinates
    set A : Set (Fin n × Fin S.m) := {x | U s x ≠ 0} with hA
    have hxA : ∀ x ∈ A, x.2 = S.p ∧ v s x.1 ≠ 0 := by
      intro x hx
      simp only [hA, hU, Set.mem_ofPred_eq] at hx
      split_ifs at hx with h
      · exact ⟨h, fun h' => hx (by rw [h', mul_zero])⟩
      · exact absurd rfl hx
    have hpart : ∀ b, blockPart A b ⊆ {S.p} := fun b i hi => (hxA _ hi).1
    by_cases hB : (visitedBlocks A).ncard ≤ 1
    · refine Or.inl ⟨fun x hx y hy => ?_, fun b =>
        admissible_mono (admissible_singleton S.h S.p) (hpart b)⟩
      exact (Set.ncard_le_one (Set.toFinite _)).1 hB x.1 ⟨x.2, hx⟩ y.1 ⟨y.2, hy⟩
    · refine Or.inr ⟨by omega, ?_, ?_, fun b => admissible_mono (admissible_singleton S.h S.p)
        (Set.insert_subset rfl (hpart b))⟩
      · refine le_trans ?_ (hv s)
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard (fun a ha => ?_) (Set.toFinite _)
        obtain ⟨i, hi⟩ := ha
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        exact (hxA _ hi).2
      · rintro a b ⟨i, hi, hiA⟩
        exact absurd (hxA _ hiA).1 hi

/-- The converse in Corollary 3.5 of the written proof, with `max r m ≥ max r a_max`. -/
theorem vMain_mem_encCone_max (S : Seed) {n r : ℕ} (Xb : Matrix (Fin n) (Fin n) ℝ)
    (hX : Xb ∈ FW n r) {γ : ℝ} (hγ : 0 ≤ γ) :
    vMain S n Xb S.α γ ∈ encCone S n (max r S.m) :=
  encCone_mono S n (le_max_left r S.m) (vMain_mem_encCone S Xb hX hγ)

end Extract
end FactorWidthTwoPptChannelCompositions
