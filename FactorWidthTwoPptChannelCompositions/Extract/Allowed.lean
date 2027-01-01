/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Extract.Dual
public import FactorWidthTwoPptChannelCompositions.Extract.Claims

/-! # Cropped supports in the dual argument

Claim 2 of Lemma 3.3 applies whether or not either block retains its pivot.
Together with Claims 1 and 3 it places the support of a cropped atom in
the family of Section 3.5. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.Extract

/-- The two cross populations already contradict survival of both entries. -/
theorem cross_exclusion {m : ℕ} (hm : 0 < m) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1)
    {a b c d : ℂ}
    (hi : τ ≤ ‖a * b‖) (hj : τ ≤ ‖c * d‖)
    (hab : ‖a‖ ^ 2 * ‖d‖ ^ 2 ≤ (τ ^ (2 * m + 1)) ^ 2)
    (hba : ‖c‖ ^ 2 * ‖b‖ ^ 2 ≤ (τ ^ (2 * m + 1)) ^ 2) : False := by
  rw [norm_mul] at hi hj
  have he := pow_le_pow_left₀ (mul_nonneg hτ.le hτ.le)
    (mul_le_mul hi hj hτ.le (by positivity)) 2
  have ht := pow_lt_self_of_lt_one₀ hτ hτ1 (show 1 < 2 * m + 1 by omega)
  apply (lt_irrefl (τ ^ 4))
  calc τ ^ 4 = (τ * τ) ^ 2 := by ring
    _ ≤ _ := he
    _ = (‖a‖ ^ 2 * ‖d‖ ^ 2) * (‖c‖ ^ 2 * ‖b‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul hab hba (by positivity) (by positivity)
    _ = (τ ^ (2 * m + 1)) ^ 4 := by ring
    _ < _ := pow_lt_pow_left₀ ht (by positivity) (by decide)

/-- The passage from the population bounds (3) to the support condition in §3.5. -/
theorem crop_allowed (S : Seed) {n k : ℕ} (x y : Fin n → Fin S.m → ℂ)
    (τ C : ℝ) (hτ : 0 < τ) (hC : 1 ≤ C) (hCτ : C ^ S.m * τ < 1)
    (hk : {z : Fin n × Fin S.m | x z.1 z.2 ≠ 0 ∨ y z.1 z.2 ≠ 0}.ncard ≤ k)
    (hin : ∀ a i j, i ≠ j → ‖x a i‖ ^ 2 * ‖y a j‖ ^ 2 ≤ C * (τ ^ (2 * S.m + 1)) ^ S.h i j)
    (hl : ∀ a b, a ≠ b → ∀ i, i ≠ S.p →
      ‖x a i‖ ^ 2 * ‖y b S.p‖ ^ 2 ≤ C * (τ ^ (2 * S.m + 1)) ^ S.h i S.p)
    (hr : ∀ a b, a ≠ b → ∀ j, j ≠ S.p →
      ‖x a S.p‖ ^ 2 * ‖y b j‖ ^ 2 ≤ C * (τ ^ (2 * S.m + 1)) ^ S.h S.p j)
    (hout : ∀ a b, a ≠ b → ∀ i j, i ≠ S.p → j ≠ S.p →
      ‖x a i‖ ^ 2 * ‖y b j‖ ^ 2 ≤ (τ ^ (2 * S.m + 1)) ^ 2) :
    KAllowed S n k {z | cropv τ (fun i => x z.1 i * y z.1 i) z.2 ≠ 0} := by
  let A : Set (Fin n × Fin S.m) := {z | cropv τ (fun i => x z.1 i * y z.1 i) z.2 ≠ 0}
  change KAllowed S n k A
  have hcrop (a i) (hi : (a, i) ∈ A) : τ ≤ ‖x a i * y a i‖ :=
    cropv_ne_zero (z := fun j => x a j * y a j) (i := i) hi
  by_cases h : (visitedBlocks A).ncard ≤ 1
  · exact Or.inl ⟨fun u hu v hv =>
      (Set.ncard_le_one (Set.toFinite _)).mp h u.1 ⟨u.2, hu⟩ v.1 ⟨v.2, hv⟩,
      fun a => admissible_crop S.h (x a) (y a) τ C hτ hC hCτ (hin a)⟩
  right
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have he : visitedBlocks A = Prod.fst '' A := by
      ext a
      constructor
      · rintro ⟨i, hi⟩; exact ⟨(a,i), hi, rfl⟩
      · rintro ⟨⟨b,i⟩, hi, rfl⟩; exact ⟨i, hi⟩
    rw [he]
    refine (Set.ncard_image_le (Set.toFinite A)).trans ((Set.ncard_le_ncard ?_ (Set.toFinite _)).trans hk)
    rintro ⟨a,i⟩ hi
    left
    intro e
    have := hcrop a i hi
    simp [e, hτ.not_ge] at this
  · rintro a b ⟨i, hip, hi⟩ ⟨j, hjp, hj⟩
    by_contra hab
    have hCm : 1 ≤ C ^ S.m := one_le_pow₀ hC
    have hτ1 : τ < 1 := by nlinarith
    exact cross_exclusion S.p.pos hτ hτ1 (hcrop a i hi) (hcrop b j hj)
      (hout a b hab i j hip hjp) (hout b a (Ne.symm hab) j i hjp hip)
  · intro a
    obtain ⟨b, hab, j, hj⟩ : ∃ b, a ≠ b ∧ b ∈ visitedBlocks A := by
      by_contra! hnone
      apply h
      apply (Set.ncard_le_one (Set.toFinite _)).mpr
      intro u hu v hv
      have hu' : a = u := by by_contra he; exact hnone u he hu
      have hv' : a = v := by by_contra he; exact hnone v he hv
      exact hu'.symm.trans hv'
    exact admissible_crop_insert S.h S.p (x a) (y a) (x b) (y b) τ C hτ hC hCτ
      (hin a) (hl a b hab) (hr b a (Ne.symm hab)) (hout a b hab)
      (fun i j hi hj => hout b a (Ne.symm hab) j i hj hi) (fun e => hj (congrFun e j))

end FactorWidthTwoPptChannelCompositions.Extract
