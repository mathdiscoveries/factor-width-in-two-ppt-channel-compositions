/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Extract.Round
public import Mathlib.Analysis.Complex.Basic

/-! # The claims about admissible supports

Claims 1, 2 and 3 in the proof of Lemma 3.3 of the written proof, for one atom `a(x, y)`, through
its parts `xa, ya` in a block `a` and `xb, yb` in another block `b`. `cropv τ z` keeps the
entries of `z` of modulus at least `τ` and sets the others to `0`. `admissible_crop`: the support
of `cropv τ (xa ⊙ ya)` is admissible when the populations `|xa i|² |ya j|²` obey the bounds (3)
inside a block. `admissible_crop_insert`: if moreover the cross populations obey the bounds (3)
between the blocks and `cropv τ (xb ⊙ yb) ≠ 0`, then the support of `cropv τ (xa ⊙ ya)` together
with `p` is admissible. Here `t = τ ^ (2 m + 1)`, `τ > 0`, `C ≥ 1` and `C ^ m τ < 1`. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions
namespace Extract

/-- The cropping of Lemma 3.3: the vector `z` with every entry of modulus less than `τ` replaced
by `0`. -/
noncomputable def cropv {ι : Type*} (τ : ℝ) (z : ι → ℂ) : ι → ℂ :=
  fun i => if τ ≤ ‖z i‖ then z i else 0

/-- The entries kept by the cropping in the proof of Lemma 3.3. -/
theorem cropv_ne_zero {ι : Type*} {τ : ℝ} {z : ι → ℂ} {i : ι} (h : cropv τ z i ≠ 0) :
    τ ≤ ‖z i‖ := by
  unfold cropv at h
  split_ifs at h with h1
  · exact h1
  · exact absurd rfl h

/-- Section 2.7 of the written proof, used in Claims 1 and 3 in the proof of Lemma 3.3. -/
theorem admissible_mono {m : ℕ} {h : Fin m → Fin m → ℤ} {S S' : Set (Fin m)}
    (hS : Admissible h S) (hsub : S' ⊆ S) : Admissible h S' := by
  obtain ⟨q, hq⟩ := hS
  exact ⟨q, fun u hu v hv huv => hq u (hsub hu) v (hsub hv) huv⟩

/-- Section 2.7 of the written proof, used in Claim 3 in the proof of Lemma 3.3 for an atom
with an empty block part. -/
theorem admissible_singleton {m : ℕ} (h : Fin m → Fin m → ℤ) (p : Fin m) :
    Admissible h {p} :=
  ⟨0, fun _ hu _ hv huv => absurd ((Set.mem_singleton_iff.1 hu).trans
    (Set.mem_singleton_iff.1 hv).symm) huv⟩

/-- Claim 1 in the proof of Lemma 3.3. -/
theorem admissible_crop {m : ℕ} (h : Fin m → Fin m → ℤ) (xa ya : Fin m → ℂ) (τ C : ℝ)
    (hτ : 0 < τ) (hC : 1 ≤ C) (hCτ : C ^ m * τ < 1)
    (hb : ∀ i j, i ≠ j → ‖xa i‖ ^ 2 * ‖ya j‖ ^ 2 ≤ C * (τ ^ (2 * m + 1)) ^ h i j) :
    Admissible h {i | cropv τ (fun i => xa i * ya i) i ≠ 0} := by
  classical
  set T := Finset.univ.filter fun i => τ ≤ ‖xa i * ya i‖ with hT
  have hadm : Admissible h (T : Set (Fin m)) := by
    refine admissible_of_products h T (fun i => ‖xa i‖ ^ 2) (fun i => ‖ya i‖ ^ 2) τ C hτ hC hCτ
      (fun u => by positivity) ?_ (fun u _ v _ huv => hb u v huv)
    intro u hu
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rw [norm_mul] at hu
    rw [← mul_pow]
    exact pow_le_pow_left₀ hτ.le hu 2
  refine admissible_mono hadm fun i hi => ?_
  simp only [Set.mem_ofPred_eq] at hi
  simpa [hT] using cropv_ne_zero hi

/-- Claims 2 and 3 in the proof of Lemma 3.3. -/
theorem admissible_crop_insert {m : ℕ} (h : Fin m → Fin m → ℤ) (p : Fin m)
    (xa ya xb yb : Fin m → ℂ) (τ C : ℝ) (hτ : 0 < τ) (hC : 1 ≤ C) (hCτ : C ^ m * τ < 1)
    (hbaa : ∀ i j, i ≠ j → ‖xa i‖ ^ 2 * ‖ya j‖ ^ 2 ≤ C * (τ ^ (2 * m + 1)) ^ h i j)
    (hbab : ∀ i, i ≠ p → ‖xa i‖ ^ 2 * ‖yb p‖ ^ 2 ≤ C * (τ ^ (2 * m + 1)) ^ h i p)
    (hbba : ∀ j, j ≠ p → ‖xb p‖ ^ 2 * ‖ya j‖ ^ 2 ≤ C * (τ ^ (2 * m + 1)) ^ h p j)
    (hab : ∀ i j, i ≠ p → j ≠ p → ‖xa i‖ ^ 2 * ‖yb j‖ ^ 2 ≤ (τ ^ (2 * m + 1)) ^ 2)
    (hba : ∀ i j, i ≠ p → j ≠ p → ‖xb j‖ ^ 2 * ‖ya i‖ ^ 2 ≤ (τ ^ (2 * m + 1)) ^ 2)
    (hvis : cropv τ (fun i => xb i * yb i) ≠ 0) :
    Admissible h (insert p {i | cropv τ (fun i => xa i * ya i) i ≠ 0}) := by
  classical
  have hCm : 1 ≤ C ^ m := one_le_pow₀ hC
  have hτ1 : τ < 1 := by nlinarith
  set T := Finset.univ.filter fun i => τ ≤ ‖xa i * ya i‖ with hT
  have hsub : {i | cropv τ (fun i => xa i * ya i) i ≠ 0} ⊆ (T : Set (Fin m)) := by
    intro i hi
    simp only [Set.mem_ofPred_eq] at hi
    simpa [hT] using cropv_ne_zero hi
  by_cases hpT : τ ≤ ‖xa p * ya p‖
  · -- `p` lies in the support: Claim 1
    have hadm : Admissible h (T : Set (Fin m)) := by
      refine admissible_of_products h T (fun i => ‖xa i‖ ^ 2) (fun i => ‖ya i‖ ^ 2) τ C hτ hC
        hCτ (fun u => by positivity) ?_ (fun u _ v _ huv => hbaa u v huv)
      intro u hu
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rw [norm_mul] at hu
      rw [← mul_pow]
      exact pow_le_pow_left₀ hτ.le hu 2
    refine admissible_mono hadm (Set.insert_subset ?_ hsub)
    simpa [hT] using hpT
  by_cases hne : ∃ i, τ ≤ ‖xa i * ya i‖
  · obtain ⟨i, hi⟩ := hne
    have hip : i ≠ p := by rintro rfl; exact hpT hi
    obtain ⟨j, hj⟩ : ∃ j, cropv τ (fun i => xb i * yb i) j ≠ 0 := by
      by_contra H
      push Not at H
      exact hvis (funext H)
    have hj' := cropv_ne_zero hj
    -- Claim 2: the coordinate visited in block `b` is `p`
    have hjp : j = p := by
      by_contra hjp
      have hm : 1 < 2 * m + 1 := by
        have := i.pos; omega
      have htτ : τ ^ (2 * m + 1) < τ := pow_lt_self_of_lt_one₀ hτ hτ1 hm
      have h1 := hab i j hip hjp
      have h2 := hba i j hip hjp
      simp only [norm_mul] at hi hj'
      have ht0 : 0 < τ ^ (2 * m + 1) := by positivity
      have e1 : τ ^ 4 ≤ (‖xa i‖ ^ 2 * ‖yb j‖ ^ 2) * (‖xb j‖ ^ 2 * ‖ya i‖ ^ 2) := by
        have := mul_le_mul hi hj' hτ.le (by positivity)
        have h4 := pow_le_pow_left₀ (by positivity) this 2
        calc τ ^ 4 = (τ * τ) ^ 2 := by ring
          _ ≤ (‖xa i‖ * ‖ya i‖ * (‖xb j‖ * ‖yb j‖)) ^ 2 := h4
          _ = _ := by ring
      have e2 : (‖xa i‖ ^ 2 * ‖yb j‖ ^ 2) * (‖xb j‖ ^ 2 * ‖ya i‖ ^ 2) ≤
          (τ ^ (2 * m + 1)) ^ 2 * (τ ^ (2 * m + 1)) ^ 2 :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      have e3 : (τ ^ (2 * m + 1)) ^ 2 * (τ ^ (2 * m + 1)) ^ 2 < τ ^ 4 := by
        have := pow_lt_pow_left₀ htτ ht0.le (by norm_num : (4 : ℕ) ≠ 0)
        calc (τ ^ (2 * m + 1)) ^ 2 * (τ ^ (2 * m + 1)) ^ 2 = (τ ^ (2 * m + 1)) ^ 4 := by ring
          _ < τ ^ 4 := this
      linarith
    subst hjp
    -- Claim 3: mixed potentials on `T ∪ {p}`
    set X : Fin m → ℝ := fun u => if u = j then ‖xb j‖ ^ 2 else ‖xa u‖ ^ 2 with hX
    set Y : Fin m → ℝ := fun u => if u = j then ‖yb j‖ ^ 2 else ‖ya u‖ ^ 2 with hY
    have hadm : Admissible h ((insert j T : Finset (Fin m)) : Set (Fin m)) := by
      refine admissible_of_products h (insert j T) X Y τ C hτ hC hCτ
        (fun u => by simp only [hX]; split_ifs <;> positivity) ?_ ?_
      · intro u hu
        rcases Finset.mem_insert.1 hu with rfl | hu
        · simp only [hX, hY, ↓reduceIte]
          rw [← mul_pow, ← norm_mul]
          exact pow_le_pow_left₀ hτ.le hj' 2
        · simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          have huj : u ≠ j := by intro e; rw [e] at hu; exact hpT hu
          simp only [hX, hY, huj, ↓reduceIte]
          rw [← mul_pow, ← norm_mul]
          exact pow_le_pow_left₀ hτ.le hu 2
      · intro u _ v _ huv
        by_cases hu : u = j
        · subst hu
          have hv : v ≠ u := fun h => huv h.symm
          simp only [hX, hY, hv, ↓reduceIte, ↓reduceIte]
          exact hbba v hv
        · by_cases hv : v = j
          · subst hv
            simp only [hX, hY, hu, ↓reduceIte, ↓reduceIte]
            exact hbab u hu
          · simp only [hX, hY, hu, hv, ↓reduceIte]
            exact hbaa u v huv
    refine admissible_mono hadm ?_
    push_cast
    exact Set.insert_subset_insert hsub
  · push Not at hne
    refine admissible_mono (admissible_singleton h p) ?_
    intro i hi
    rcases hi with rfl | hi
    · rfl
    · simp only [Set.mem_ofPred_eq] at hi
      exact absurd (cropv_ne_zero hi) (not_le.2 (hne i))

end Extract
end FactorWidthTwoPptChannelCompositions
