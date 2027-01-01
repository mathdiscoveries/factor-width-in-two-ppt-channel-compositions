/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Gap.Core
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The NO direction

Lemma 4.3 of the written proof in entrywise form. `P` is the matrix of the orthogonal projection
of `ℝ^N` onto the orthogonal complement of the range of `F`, and `T = 81 P - e_0 e_0ᵀ`. For a
list `L` with `LitNo L` (at least one clause, and every assignment makes at most `15/16` of the
clauses true) we prove
`vᵀ T v ≥ 0` for every real `v` with at most `K` nonzero coordinates (Lemma 4.3(a), from the
estimate of `Core`), `Tr(T Y_φ) = -1` (Lemma 4.3(b)), and then, since `|P_xy| ≤ 1`, that every
`Z ∈ FW_K` has an entry with `(81 N² + 1) |Z_xy - (Y_φ)_xy| ≥ 1` (in place of the Frobenius
distance of Lemma 4.3(c)). -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.Gap

open Finset Matrix

variable (L : List (ℕ × Bool))

/-- The linear map `F(a, u) = a f + R u` of Section 4.2 of the written proof, with values in
`EuclideanSpace ℝ (Fin N)`. -/
def fMap : (ℝ × (ℕ × ℕ → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (25 * (L.length / 3) + 1)) where
  toFun p := WithLp.toLp 2 (fun x => fVec L (L.length / 3) p.1 p.2 x)
  map_add' p q := by
    rw [← WithLp.toLp_add]
    congr 1
    funext x
    simp only [fVec, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, mul_add, sum_add_distrib]
    ring
  map_smul' c p := by
    rw [RingHom.id_apply, ← WithLp.toLp_smul]
    congr 1
    funext x
    simp only [fVec, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun i _ => by ring

/-- The orthogonal projection `P` of Lemma 4.3 onto the orthogonal complement of the range of `F`,
written as `v ↦ v - Π v` with `Π` the orthogonal projection onto the range. -/
noncomputable def qMap : EuclideanSpace ℝ (Fin (25 * (L.length / 3) + 1)) →L[ℝ]
    EuclideanSpace ℝ (Fin (25 * (L.length / 3) + 1)) :=
  ContinuousLinearMap.id ℝ _ - (LinearMap.range (fMap L)).starProjection

/-- The matrix of `qMap`: its entry `(x, y)` is coordinate `x` of `P e_y`. -/
noncomputable def pMat : Matrix (Fin (25 * (L.length / 3) + 1)) (Fin (25 * (L.length / 3) + 1)) ℝ :=
  Matrix.of fun x y => (qMap L (EuclideanSpace.single y 1)) x

/-- Lemma 4.3 of the written proof, the projector `P`. -/
theorem qMap_apply (v : EuclideanSpace ℝ (Fin (25 * (L.length / 3) + 1))) :
    qMap L v = v - (LinearMap.range (fMap L)).starProjection v := rfl

/-- Lemma 4.3 of the written proof, the matrix of `P`. -/
theorem pMat_mulVec (w : Fin (25 * (L.length / 3) + 1) → ℝ) :
    pMat L *ᵥ w = (qMap L (WithLp.toLp 2 w)).ofLp := by
  have hw : WithLp.toLp 2 w = ∑ y, w y • EuclideanSpace.single y (1 : ℝ) := by
    ext x
    simp [Pi.single_apply]
  rw [hw, map_sum]
  ext x
  simp only [mulVec, dotProduct, pMat, of_apply, map_smul, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun y _ => mul_comm _ _

/-- Proof of Lemma 4.3(a). -/
theorem inner_qMap (v : EuclideanSpace ℝ (Fin (25 * (L.length / 3) + 1))) :
    inner ℝ v (qMap L v) = ‖qMap L v‖ ^ 2 := by
  have h0 : inner ℝ ((LinearMap.range (fMap L)).starProjection v) (qMap L v) = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ v)
      (Submodule.sub_starProjection_mem_orthogonal v)
  have : v = qMap L v + (LinearMap.range (fMap L)).starProjection v := by
    rw [qMap_apply]; abel
  have e : inner ℝ v (qMap L v) =
      inner ℝ (qMap L v + (LinearMap.range (fMap L)).starProjection v) (qMap L v) := by
    rw [← this]
  rw [e, inner_add_left, h0, add_zero, real_inner_self_eq_norm_sq]

/-- Proof of Lemma 4.3(a). -/
theorem dot_pMat (w : Fin (25 * (L.length / 3) + 1) → ℝ) :
    w ⬝ᵥ pMat L *ᵥ w = ‖qMap L (WithLp.toLp 2 w)‖ ^ 2 := by
  rw [← inner_qMap, EuclideanSpace.inner_eq_star_dotProduct, pMat_mulVec, dotProduct_comm]
  simp

/-- Needed for the entries of `P` (proof of Lemma 4.3(c)). -/
theorem norm_qMap_le (v : EuclideanSpace ℝ (Fin (25 * (L.length / 3) + 1))) :
    ‖qMap L v‖ ≤ ‖v‖ := by
  have h := inner_qMap L v
  have h2 := real_inner_le_norm v (qMap L v)
  have h3 := norm_nonneg (qMap L v)
  have h4 := norm_nonneg v
  nlinarith

/-- Proof of Lemma 4.3(c), in place of the bound on `‖P‖_F`. -/
theorem abs_pMat_le (x y : Fin (25 * (L.length / 3) + 1)) : |pMat L x y| ≤ 1 := by
  have h1 := PiLp.norm_apply_le (qMap L (EuclideanSpace.single y (1 : ℝ))) x
  have h2 := norm_qMap_le L (EuclideanSpace.single y (1 : ℝ))
  rw [PiLp.norm_single, norm_one] at h2
  rw [Real.norm_eq_abs] at h1
  exact h1.trans h2

/-- Proof of Lemma 4.3(a), the decomposition `v = F(a, u) + P v`. -/
theorem exists_fMap (v : EuclideanSpace ℝ (Fin (25 * (L.length / 3) + 1))) :
    ∃ p, fMap L p = v - qMap L v := by
  have := Submodule.starProjection_apply_mem (LinearMap.range (fMap L)) v
  obtain ⟨p, hp⟩ := LinearMap.mem_range.mp this
  exact ⟨p, by rw [hp, qMap_apply]; abel⟩

/-- Proof of Lemma 4.3(b). -/
theorem qMap_fMap (p : ℝ × (ℕ × ℕ → ℝ)) : qMap L (fMap L p) = 0 := by
  rw [qMap_apply, Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self _ p),
    sub_self]

/-- The matrix `T = 81 P - e_0 e_0ᵀ` of Lemma 4.3. -/
noncomputable def tMat : Matrix (Fin (25 * (L.length / 3) + 1)) (Fin (25 * (L.length / 3) + 1)) ℝ :=
  (81 : ℝ) • pMat L - Matrix.single 0 0 1

/-- Lemma 4.3(a) of the written proof, for real vectors. -/
theorem tMat_nonneg (hno : LitNo L) (w : Fin (25 * (L.length / 3) + 1) → ℝ)
    (hw : (univ.filter fun i => w i ≠ 0).card ≤
      12 * (L.length / 3) + 1 + (12 * (L.length / 3) + 1) / 256) :
    0 ≤ w ⬝ᵥ tMat L *ᵥ w := by
  have hsingle : w ⬝ᵥ Matrix.single 0 0 (1 : ℝ) *ᵥ w = w 0 * w 0 := by
    rw [single_mulVec]
    simp [dotProduct, Function.update_apply]
  rw [tMat, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, dot_pMat, hsingle,
    smul_eq_mul]
  set e := ‖qMap L (WithLp.toLp 2 w)‖ with he
  obtain ⟨p, hp⟩ := exists_fMap L (WithLp.toLp 2 w)
  let v : ℕ → ℝ := fun x => if h : x < 25 * (L.length / 3) + 1 then w ⟨x, h⟩ else 0
  have hv : ∀ x < 25 * (L.length / 3) + 1, |v x - fVec L (L.length / 3) p.1 p.2 x| ≤ e := by
    intro x hx
    have h1 : fVec L (L.length / 3) p.1 p.2 x = (fMap L p).ofLp ⟨x, hx⟩ := rfl
    rw [h1, hp]
    simp only [v, hx, ↓reduceDIte, PiLp.sub_apply, sub_sub_cancel]
    have := PiLp.norm_apply_le (qMap L (WithLp.toLp 2 w)) ⟨x, hx⟩
    rwa [Real.norm_eq_abs] at this
  have hs : ∑ x ∈ range (25 * (L.length / 3) + 1), (if v x ≠ 0 then 1 else 0) ≤
      12 * (L.length / 3) + 1 + (12 * (L.length / 3) + 1) / 256 := by
    rw [← card_fin_filter]
    refine le_of_eq_of_le ?_ hw
    congr 1
    refine filter_congr fun x _ => ?_
    have hx := x.isLt
    simp only [v, hx, ↓reduceDIte, Fin.eta]
  have ha := no_core L hno v p.1 p.2 e (norm_nonneg _) hv hs
  have h0 := hv 0 (by omega)
  rw [fVec_zero] at h0
  have hv0 : v 0 = w 0 := by simp [v]
  rw [hv0] at h0
  have : |w 0| ≤ 9 * e := by
    have := abs_sub_abs_le_abs_sub (w 0) p.1
    linarith
  have h9 : w 0 * w 0 ≤ (9 * e) * (9 * e) := by
    rw [← abs_mul_abs_self]
    exact mul_self_le_mul_self (abs_nonneg _) this
  nlinarith

/-- Proof of Lemma 4.3(b), `P Y_φ = 0`. -/
theorem yMat_col (x : Fin (25 * (L.length / 3) + 1)) :
    fMap L ((fVal (L.length / 3) x : ℝ), fun i => 12 * (L.length / 3 : ℕ) *
      (rowVal L (L.length / 3) x i : ℝ)) =
      WithLp.toLp 2 (fun y => ((yMat L).map ((↑) : ℚ → ℝ)) y x) := by
  rw [yMat_real_eq]
  simp only [fMap, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  funext y
  simp only [fVec, Matrix.add_apply, vecMulVec_apply,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, fR, colR, mul_sum]
  congr 1
  · ring
  · exact sum_congr rfl fun i _ => by ring

/-- Lemma 4.3(b) of the written proof. -/
theorem trace_tMat_yMat :
    (tMat L * (yMat L).map ((↑) : ℚ → ℝ)).trace = -1 := by
  have hP : (pMat L * (yMat L).map ((↑) : ℚ → ℝ)).trace = 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine sum_eq_zero fun x _ => ?_
    have := congrFun (pMat_mulVec L (fun y => ((yMat L).map ((↑) : ℚ → ℝ)) y x)) x
    rw [← yMat_col, qMap_fMap] at this
    simpa [mulVec, dotProduct] using this
  rw [tMat, Matrix.sub_mul, trace_sub, Matrix.smul_mul, trace_smul, hP, trace_single_mul]
  simp [yMat, yEntry_zero_zero']

/-- Lemma 4.3(c) of the written proof, in entrywise form. -/
theorem yMat_no' (hno : LitNo L) :
    ∀ Z ∈ FW (25 * (L.length / 3) + 1)
        (12 * (L.length / 3) + 1 + (12 * (L.length / 3) + 1) / 256),
      ∃ x y, 1 ≤ (81 * ((25 * (L.length / 3) + 1 : ℕ) : ℝ) ^ 2 + 1) *
        |Z x y - ((yMat L x y : ℚ) : ℝ)| := by
  intro Z hZ
  by_contra hcon
  push Not at hcon
  set Y := (yMat L).map ((↑) : ℚ → ℝ) with hY
  have hZ' : Z ∈ GFW (Fin (25 * (L.length / 3) + 1)) _ := hZ
  have h1 := trace_mul_nonneg_of_GFW (tMat L) (fun w hw => tMat_nonneg L hno w hw) hZ'
  have h2 := trace_tMat_yMat L
  rw [← hY] at h2
  set D := Z - Y with hD
  have hTD : (tMat L * D).trace = 81 * (pMat L * D).trace - D 0 0 := by
    rw [tMat, Matrix.sub_mul, trace_sub, Matrix.smul_mul, trace_smul, trace_single_mul]
    simp
  have hge : 1 ≤ (tMat L * D).trace := by
    rw [hD, Matrix.mul_sub, trace_sub]; linarith
  set c : ℝ := 81 * ((25 * (L.length / 3) + 1 : ℕ) : ℝ) ^ 2 + 1 with hc
  have hcpos : 0 < c := by positivity
  have hDc : ∀ x y, c * |D x y| < 1 := fun x y => by
    have := hcon x y
    simpa [hD, hY] using this
  have hne : (univ : Finset (Fin (25 * (L.length / 3) + 1))).Nonempty := univ_nonempty
  have hsum : c * ∑ x, ∑ y, |D y x| < ((25 * (L.length / 3) + 1 : ℕ) : ℝ) ^ 2 := by
    rw [mul_sum]
    calc ∑ x, c * ∑ y, |D y x| = ∑ x, ∑ y, c * |D y x| := by
          simp only [mul_sum]
      _ < ∑ _x : Fin (25 * (L.length / 3) + 1), ∑ _y : Fin (25 * (L.length / 3) + 1),
          (1 : ℝ) :=
          sum_lt_sum_of_nonempty hne fun x _ => sum_lt_sum_of_nonempty hne fun y _ => hDc y x
      _ = ((25 * (L.length / 3) + 1 : ℕ) : ℝ) ^ 2 := by simp; ring
  have hPD : |(pMat L * D).trace| ≤ ∑ x, ∑ y, |D y x| := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_pMat_le L x y)
  have h00 := hDc 0 0
  have : c * (tMat L * D).trace < c := by
    rw [hTD]
    have a1 := neg_abs_le (pMat L * D).trace
    have a2 := le_abs_self (pMat L * D).trace
    have a3 := neg_abs_le (D 0 0)
    nlinarith
  nlinarith

end FactorWidthTwoPptChannelCompositions.Gap
