/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Encoding.Main
public import FactorWidthTwoPptChannelCompositions.Encoding.Positive
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Algebra.Order.Star.Real

/-! # Theorem A

Section 3.6 of the written proof: for every seed `S`, every `n ≥ 1` and every real positive
semidefinite `n × n` matrix `X` there are two real strictly PPT DOC channels of order
`2 m n` (`m = S.m`) with the properties of part (A). -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions

open Matrix
open scoped ENNReal


namespace TheoremA

/-- A point outside a closed set of matrices has an entrywise neighbourhood outside it; this is
how Section 3.6 uses that `FW_k` is closed. -/
theorem exists_entry_ball {n : ℕ} (U : Set (Matrix (Fin n) (Fin n) ℝ)) (hU : IsClosed U)
    (X : Matrix (Fin n) (Fin n) ℝ) (hX : X ∉ U) :
    ∃ δ > 0, ∀ Y : Matrix (Fin n) (Fin n) ℝ, (∀ a b, |Y a b - X a b| < δ) → Y ∉ U := by
  let _ := (Matrix.normedAddCommGroup : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℝ))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU.isOpen_compl X hX
  refine ⟨δ, hδ, fun Y hY => hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, Matrix.norm_lt_iff hδ]
  intro a b
  simpa [Real.norm_eq_abs] using hY a b

/-- Reduces the lower bound `fw X ≤ w` of Theorem A to the natural numbers `k ≥ w`. -/
theorem enat_le_of_forall {a b : ℕ∞} (h : ∀ k : ℕ, b ≤ k → a ≤ k) : a ≤ b := by
  induction b using ENat.recTopCoe with
  | top => exact le_top
  | coe k => exact h k le_rfl

end TheoremA

open TheoremA in
/-- Theorem A of the written proof, for a given seed. -/
theorem encoding_of_seed (S : Seed) : ∀ n : ℕ, 1 ≤ n → ∀ X : Matrix (Fin n) (Fin n) ℝ,
    X.PosSemidef → ∃ T₁ T₂ : DOCTriple (2 * S.m * n),
      T₁.IsRealDOC ∧ T₂.IsRealDOC ∧ IsChannel (docMap T₁) ∧ IsChannel (docMap T₂) ∧
      IsStrictPPT (docMap T₁) ∧ IsStrictPPT (docMap T₂) ∧
      IsEntanglementBreaking (docMap T₁ ∘ docMap T₂) ∧
      fw T₁.B ≤ S.m ∧ fw T₁.C ≤ S.m ∧ fw T₂.B ≤ S.m ∧ fw T₂.C ≤ S.m ∧
      fw (T₁.comp T₂).B ≤ S.m ∧ fw (T₁.comp T₂).C ≤ S.m ∧
      fw X ≤ tcpWidth (T₁.comp T₂) ∧ tcpWidth (T₁.comp T₂) ≤ max (S.m : ℕ∞) (fw X) ∧
      ((S.m : ℕ∞) ≤ fw X → tcpWidth (T₁.comp T₂) = fw X) := by
  classical
  obtain ⟨c₀, κ, C₁₁, C₁₃, C₆, hc₀, hC₁₁, hC₁₃, hC₆, hcα, H⟩ := encode_constants S
  intro n hn X hX
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  -- normalization `X̄ = μ⁻¹ X` with `μ = 1 + tr X`
  set μ : ℝ := 1 + ∑ a, X a a with hμ
  have hdiag : ∀ a, 0 ≤ X a a := fun a => hX.diag_nonneg
  have hμpos : 0 < μ := by
    have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => hdiag a
    linarith
  set Xb : Matrix (Fin n) (Fin n) ℝ := μ⁻¹ • X with hXbdef
  have hXb : Xb.PosSemidef := hX.smul (inv_nonneg.mpr hμpos.le)
  have hXb1 : ∀ a, Xb a a ≤ 1 := by
    intro a
    have hle : X a a ≤ μ := by
      have := Finset.single_le_sum (fun b (_ : b ∈ Finset.univ) => hdiag b) (Finset.mem_univ a)
      linarith
    simp only [hXbdef, Matrix.smul_apply, smul_eq_mul]
    rw [inv_mul_le_iff₀ hμpos]
    linarith
  have hmem : ∀ k, Xb ∈ FW n k ↔ X ∈ FW n k := fun k =>
    GFW_smul_iff (ι := Fin n) X (inv_pos.mpr hμpos)
  have hXbn : Xb ∈ FW n n := by
    have := GFW_of_posSemidef hXb
    rw [Fintype.card_fin] at this
    exact this
  -- the closed set of matrices of small factor width that `X̄` avoids
  set U : Set (Matrix (Fin n) (Fin n) ℝ) :=
    ⋃ k ∈ (Finset.range (n + 1)).filter (fun k => Xb ∉ FW n k), FW n k with hU
  have hUc : IsClosed U := isClosed_biUnion_finset fun k _ => isClosed_GFW (ι := Fin n) k
  have hXbU : Xb ∉ U := by
    intro hXU
    obtain ⟨k, hk, hXk⟩ := Set.mem_iUnion₂.mp hXU
    exact (Finset.mem_filter.mp hk).2 hXk
  obtain ⟨δ, hδ, hball⟩ := exists_entry_ball U hUc Xb hXbU
  -- the choice of `τ`
  have hC₁₃R : (0 : ℝ) < C₁₃ := by exact_mod_cast hC₁₃
  have hC₁₁R : (0 : ℝ) < C₁₁ := by exact_mod_cast hC₁₁
  have hK : 0 < C₆ * (n : ℝ) ^ 4 + 1 := by positivity
  set τ : ℝ := min (1 / (C₁₃ : ℝ)) (δ / (2 * (C₆ * (n : ℝ) ^ 4 + 1))) with hτdef
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  have hτC : τ * C₁₃ ≤ 1 := by
    have := min_le_left (1 / (C₁₃ : ℝ)) (δ / (2 * (C₆ * (n : ℝ) ^ 4 + 1)))
    calc τ * C₁₃ ≤ 1 / (C₁₃ : ℝ) * C₁₃ := mul_le_mul_of_nonneg_right this hC₁₃R.le
      _ = 1 := by field_simp
  have herr : C₆ * (n : ℝ) ^ 4 * τ < δ := by
    have h1 := min_le_right (1 / (C₁₃ : ℝ)) (δ / (2 * (C₆ * (n : ℝ) ^ 4 + 1)))
    have h2 : (C₆ * (n : ℝ) ^ 4 + 1) * τ ≤ δ / 2 := by
      calc (C₆ * (n : ℝ) ^ 4 + 1) * τ
          ≤ (C₆ * (n : ℝ) ^ 4 + 1) * (δ / (2 * (C₆ * (n : ℝ) ^ 4 + 1))) :=
            mul_le_mul_of_nonneg_left h1 hK.le
        _ = δ / 2 := by field_simp
    nlinarith
  set t : ℝ := τ ^ (2 * S.m + 1) with ht
  have htpos : 0 < t := pow_pos hτ _
  set s : ℝ := (c₀ : ℝ) / n with hs
  have hspos : 0 ≤ s := by positivity
  -- the diagonal filters
  set cA : Idx n S.m → ℝ := colSum (encA S n t s) with hcA
  have hcApos : ∀ j, 0 < cA j := fun j => Positive.colSum_encA_pos S n htpos hspos j
  set g : Idx n S.m → ℝ := fun j => (Real.sqrt (cA j))⁻¹ with hg
  have hgpos : ∀ j, 0 < g j := fun j => inv_pos.mpr (Real.sqrt_pos.mpr (hcApos j))
  have hgn : ∀ j, cA j * g j ^ 2 = 1 := by
    intro j
    simp only [hg, inv_pow, Real.sq_sqrt (hcApos j).le]
    exact mul_inv_cancel₀ (hcApos j).ne'
  have hαnn : 0 ≤ S.α := S.α_pos.le
  have hR : ((n : ℝ) - 1) * s ^ 2 ≤ S.α := Positive.encR_cond hn hcα
  set fD : Idx n S.m → ℝ := fVec (encD S n Xb t S.α s κ) g with hfD
  have hfDpos : ∀ j, 0 < fD j := fun j =>
    Positive.fVec_pos_of (Positive.encD_nonneg S n hXb κ htpos hspos hαnn hR) g j
      (Positive.encD_self_pos S n Xb t S.α s κ j) (hgpos j).ne'
  set g' : Idx n S.m → ℝ := fun j => (Real.sqrt (fD j))⁻¹ with hg'
  have hg'pos : ∀ j, 0 < g' j := fun j => inv_pos.mpr (Real.sqrt_pos.mpr (hfDpos j))
  have hg'n : ∀ j, fD j * g' j ^ 2 = 1 := by
    intro j
    simp only [hg', inv_pow, Real.sq_sqrt (hfDpos j).le]
    exact mul_inv_cancel₀ (hfDpos j).ne'
  set ε : ℝ := t ^ 5 / (8 * C₁₁) with hε
  have hεpos : 0 < ε := by positivity
  have hεle : ε * (8 * C₁₁) ≤ t ^ 5 := by
    rw [hε]; field_simp; exact le_rfl
  have hP := H n hn Xb hXb hXb1 τ hτ hτC S.α le_rfl
    (le_add_of_nonneg_right (sq_nonneg _)) 0 ε g g' le_rfl
    (by rw [zero_mul]; positivity) hεpos hεle hgpos hg'pos
    (fun j => by rw [hgn j]; norm_num) (fun j => by rw [hg'n j]; norm_num)
  obtain ⟨hR₁, hR₂, hC₁, hC₂, hch₁, hch₂, hs₁, hs₂, hEB, hf₁, hf₂, hfB, hfC, hcol, hup, hlow⟩ :=
    hP
  set T₁ := finalOuter S n t s g ε
  set T₂ := finalInner S n Xb t S.α s κ g g' ε
  -- the lower bound
  have hlower : fw X ≤ tcpWidth (T₁.comp T₂) := by
    apply enat_le_of_forall
    intro k hk
    rw [tcpWidth_le_iff] at hk
    rw [fw_le_iff, ← hmem]
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · exfalso
      have hA := GInTCP.eq_zero_of_zero ((inTCP_iff _).mp hk)
      have hd : 0 < 2 * S.m * n := by
        have := S.three_le
        positivity
      have := hcol ⟨0, hd⟩
      rw [hA] at this
      simp at this
    · obtain ⟨Xh, hXh, hclose⟩ := hlow k hk1 hk
      by_contra hnot
      have hkn : k < n + 1 := by
        by_contra hkn
        exact hnot (GFW_mono (ι := Fin n) (by omega) hXbn)
      refine hball Xh (fun a b => lt_of_le_of_lt (hclose a b) herr) ?_
      exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkn, hnot⟩, hXh⟩
  -- the upper bound
  have hupper : tcpWidth (T₁.comp T₂) ≤ max (S.m : ℕ∞) (fw X) := by
    induction h : fw X using ENat.recTopCoe with
    | top => simp
    | coe k =>
      have hXk : X ∈ FW n k := (fw_le_iff X k).mp h.le
      have hXbk : Xb ∈ FW n (max k 2) :=
        GFW_mono (ι := Fin n) (le_max_left k 2) ((hmem k).mpr hXk)
      have hT := hup (max k 2) (le_max_right k 2) hXbk
      have hmax : max (max k 2) S.m = max k S.m := by
        have := S.three_le
        omega
      rw [hmax] at hT
      have := (tcpWidth_le_iff _ _).mpr hT
      refine this.trans ?_
      rcases le_total k S.m with hkm | hkm
      · rw [max_eq_right hkm]; exact le_max_left _ _
      · rw [max_eq_left hkm]; exact le_max_right _ _
  refine ⟨T₁, T₂, hR₁, hR₂, hch₁, hch₂, hs₁, hs₂, ?_, hf₁, ?_, hf₂, ?_, hfB, hfC, hlower,
    hupper, ?_⟩
  · rw [← docMap_comp_eq]; exact hEB
  · rw [hC₁]; exact hf₁
  · rw [hC₂]; exact hf₂
  · intro hm
    exact le_antisymm (hupper.trans (max_eq_right hm).le) hlower

end FactorWidthTwoPptChannelCompositions
