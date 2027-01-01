/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Gap.Supports

/-! # Appendix B, extra coordinates and private variables

For the minimum over supports we may spend an extra coordinate directly on
a clause whenever a private pair was completed. Redundant deletions and
dummy pairs can be replaced by unused slot pairs. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.Gap
open Finset

/-- Retain the deletions of variable and global pairs. -/
def front (m : ℕ) (D : Finset ℕ) := (range (4 * m)).filter (· ∈ D)

/-- A deleted clause or either of its completed private pairs frees the clause. -/
def freed (m : ℕ) (D B : Finset ℕ) := (range m).filter fun c =>
  c ∈ B ∨ 4 * m + 2 * c ∈ D ∨ 4 * m + 2 * c + 1 ∈ D

/-- Each effective deletion uses at least one extra coordinate. -/
theorem deletion_count (m : ℕ) (D B : Finset ℕ) (hd : D ⊆ range (12 * m)) (hb : B ⊆ range m) :
    (front m D).card + (freed m D B).card ≤ D.card + B.card := by
  have count (s t : Finset ℕ) (hs : s ⊆ t) :
      s.card = ∑ j ∈ t, (if j ∈ s then 1 else 0 : ℕ) := by
    rw [← card_filter, show t.filter (· ∈ s) = s by ext; simp; grind]
  let f : ℕ → ℕ := fun j => if j ∈ D then 1 else 0
  have he : D.card = (front m D).card +
      ∑ c ∈ range m, (f (4 * m + 2 * c) + f (4 * m + 2 * c + 1)) +
      ∑ t ∈ range (6 * m), f (6 * m + t) := by
    rw [count _ _ hd, front, card_filter]
    change ∑ j ∈ range (12 * m), f j = _
    rw [show 12 * m = 4 * m + 2 * m + 6 * m by ring, sum_range_add, sum_range_add,
      sum_range_mul_split 2 m]
    simp only [sum_range_succ, sum_range_zero, zero_add, add_zero,
      show 4 * m + 2 * m = 6 * m by ring, ← add_assoc, f]
  have he' : (freed m D B).card ≤
      (∑ c ∈ range m, (f (4 * m + 2 * c) + f (4 * m + 2 * c + 1))) + B.card := by
    rw [count _ _ hb, ← sum_add_distrib, freed, card_filter]
    refine sum_le_sum fun c _ => ?_
    unfold f
    split_ifs <;> first | omega | tauto
  omega

variable (L : List (ℕ × Bool))
local notation "M" => (L.length / 3)
variable (D B : Finset ℕ)

/-- The reduced quadratic, with slot and clause deletions. -/
noncomputable def reduced (σ : ℕ × ℕ → ℝ) (s : ℕ → ℝ) (w : ℕ × ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (4 * M), cost D j (1 - σ (pairIdx L M (2 * j + 1)) *
    w (pairIdx L M (2 * j + 1))) +
    (1 / 3) * ∑ c ∈ range M, cost B c (rRow L c w + s c)

theorem reduced_empty (σ s w) : reduced L ∅ ∅ σ s w = phiObj L M σ s w := by
  simp [reduced, cost, phiObj]

theorem reduced_anti (D' B' : Finset ℕ) (hd : D ⊆ D') (hb : B ⊆ B') (σ s w) :
    reduced L D' B' σ s w ≤ reduced L D B σ s w :=
  add_le_add (sum_le_sum fun _ _ => cost_anti hd _ _)
    (mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => cost_anti hb _ _) (by norm_num))

/-- Lower comparison for arbitrary extra coordinates. -/
theorem reduced_le (w : ℕ × ℕ → ℝ) :
    ∃ σ : ℕ × ℕ → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧ ∃ s : ℕ → ℝ,
      (∀ c, s c = 2 ∨ s c = 0 ∨ s c = -2) ∧
      reduced L (front M D) (freed M D B) σ s w ≤ maskedGamma L D B w := by
  refine ⟨fun i => sgnR (w i), fun i => sgnR_cases _,
    fun c => sgnR (w (2, 2 * c)) + sgnR (w (2, 2 * c + 1)), fun c => ?_, ?_⟩
  · dsimp only
    rcases sgnR_cases (w (2, 2 * c)) with h | h <;> rcases sgnR_cases (w (2, 2 * c + 1)) with
      h' | h' <;> rw [h, h'] <;> norm_num
  let f := fun j => cost D j (1 - |w (pairIdx L M (2 * j + 1))|)
  have hfirst : ∑ j ∈ range (4 * M), cost (front M D) j
      (1 - sgnR (w (pairIdx L M (2 * j + 1))) * w (pairIdx L M (2 * j + 1))) =
      ∑ j ∈ range (4 * M), f j := by
    refine sum_congr rfl fun j hj => ?_
    simp only [f, cost, front, mem_filter, hj, true_and, ← sgnR_mul]
  have hpriv : ∀ c ∈ range M, (1 / 3) * cost (freed M D B) c (rRow L c w +
      (sgnR (w (2, 2 * c)) + sgnR (w (2, 2 * c + 1)))) ≤
      f (4 * M + 2 * c) + f (4 * M + 2 * c + 1) + cost B c (cRow L c w) := by
    intro c hc
    by_cases h : c ∈ freed M D B
    · rw [cost, ite_eq_left h, mul_zero]
      exact add_nonneg (add_nonneg (cost_nonneg ..) (cost_nonneg ..)) (cost_nonneg ..)
    rw [cost, ite_eq_right h]
    simp only [freed, mem_filter, hc, true_and, not_or] at h
    simp only [f, cost, ite_eq_right h.1, ite_eq_right h.2.1, ite_eq_right h.2.2]
    have hc' := mem_range.mp hc
    rw [pairIdx_priv L M _ (by omega),
      show 4 * M + 2 * c + 1 = 4 * M + (2 * c + 1) by ring, pairIdx_priv L M _ (by omega),
      sgnR_sq, sgnR_sq]
    have := priv_bound (rRow L c w + (sgnR (w (2, 2 * c)) + sgnR (w (2, 2 * c + 1))))
      (w (2, 2 * c) - sgnR (w (2, 2 * c))) (w (2, 2 * c + 1) - sgnR (w (2, 2 * c + 1)))
    have e : cRow L c w = rRow L c w + (sgnR (w (2, 2 * c)) + sgnR (w (2, 2 * c + 1))) +
        (w (2, 2 * c) - sgnR (w (2, 2 * c))) + (w (2, 2 * c + 1) - sgnR (w (2, 2 * c + 1))) := by
      unfold cRow rRow; ring
    rw [e]; linarith
  have hp := sum_le_sum hpriv
  rw [← mul_sum, sum_add_distrib] at hp
  have hd : 0 ≤ ∑ t ∈ range (6 * M), f (6 * M + t) := sum_nonneg fun _ _ => cost_nonneg ..
  rw [reduced, hfirst, maskedGamma, sum_pairs_split]
  unfold f at hp hd ⊢
  linarith

/-- Conversely, realize clause deletions directly, taking both private
variables to be one at a deleted clause. -/
theorem reduced_ge (σ : ℕ × ℕ → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (s : ℕ → ℝ)
    (hs : ∀ c, s c = 2 ∨ s c = 0 ∨ s c = -2) (v : ℕ × ℕ → ℝ) :
    ∃ w, maskedGamma L D B w ≤ reduced L D B σ s v := by
  let w := fun i : ℕ × ℕ => if i.1 = 2 ∧ i.2 / 2 ∈ B then (1 : ℝ) else wOf L s v i
  refine ⟨w, ?_⟩
  let f := fun j => cost D j (1 - |w (pairIdx L M (2 * j + 1))|)
  have hr (c) : rRow L c w = rRow L c v := by simp [rRow, w, wOf]
  have hfirst : ∀ j ∈ range (4 * M), f j ≤
      cost D j (1 - σ (pairIdx L M (2 * j + 1)) * v (pairIdx L M (2 * j + 1))) := by
    intro j hj
    have h01 := pairIdx_fst_lt4 L j (mem_range.mp hj)
    have e : w (pairIdx L M (2 * j + 1)) = v (pairIdx L M (2 * j + 1)) := by
      rcases h01 with h | h <;> simp [w, wOf, h]
    simp only [f, e, cost]
    split
    · exact le_rfl
    set i := pairIdx L M (2 * j + 1)
    have hh := abs_sq_le (v i) (σ i) (hσ i)
    rcases hσ i with h | h <;> rw [h] at hh ⊢ <;> nlinarith
  have hpriv : ∀ c ∈ range M, f (4 * M + 2 * c) + f (4 * M + 2 * c + 1) +
      cost B c (cRow L c w) ≤ (1 / 3) * cost B c (rRow L c v + s c) := by
    intro c hc
    have hc' := mem_range.mp hc
    unfold f
    rw [pairIdx_priv L M _ (by omega),
      show 4 * M + 2 * c + 1 = 4 * M + (2 * c + 1) by ring, pairIdx_priv L M _ (by omega)]
    by_cases h : c ∈ B
    · simp [cost, w, h, show (2 * c + 1) / 2 = c by omega]
    have upper (j : ℕ) (x : ℝ) : cost D j x ≤ x ^ 2 := by
      unfold cost; split <;> simp [sq_nonneg]
    refine le_trans (add_le_add_left (add_le_add (upper _ _) (upper _ _)) _) ?_
    rw [cost, ite_eq_right h, cost, ite_eq_right h]
    have e1 : w (2, 2 * c) = tOf (s c) 0 - (rRow L c v + s c) / 3 := by
      simp [w, h, wOf, show 2 * c / 2 = c by omega]
    have e2 : w (2, 2 * c + 1) = tOf (s c) 1 - (rRow L c v + s c) / 3 := by
      simp [w, h, wOf, show (2 * c + 1) / 2 = c by omega, show (2 * c + 1) % 2 = 1 by omega]
    have ec : cRow L c (w) = rRow L c (w) + w (2, 2 * c) +
        w (2, 2 * c + 1) := by unfold cRow rRow; ring
    rw [ec, hr, e1, e2]
    have ht0 : tOf (s c) 0 = 1 ∨ tOf (s c) 0 = -1 := by unfold tOf; split_ifs <;> simp
    have ht1 : tOf (s c) 1 = 1 ∨ tOf (s c) 1 = -1 := by unfold tOf; split_ifs <;> simp
    have hsum : tOf (s c) 0 + tOf (s c) 1 = s c := by
      unfold tOf; rcases hs c with h | h | h <;> rw [h] <;> norm_num
    have b0 := abs_sq_le (tOf (s c) 0 - (rRow L c v + s c) / 3) _ ht0
    have b1 := abs_sq_le (tOf (s c) 1 - (rRow L c v + s c) / 3) _ ht1
    have : rRow L c v + (tOf (s c) 0 - (rRow L c v + s c) / 3) +
        (tOf (s c) 1 - (rRow L c v + s c) / 3) = (rRow L c v + s c) / 3 := by
      linarith
    rw [this]
    nlinarith
  have hdum : ∀ t ∈ range (6 * M), f (6 * M + t) = 0 := by
    intro t ht
    have ht' := mem_range.mp ht
    have hk := (kind_of M (2 * (6 * M + t) + 1)).2.2.2.1 (by omega) (by omega)
    simp [f, cost, w, wOf, pairIdx, hk.1]
  have h1 := sum_le_sum hfirst
  have h2 := sum_le_sum hpriv
  rw [← mul_sum, sum_add_distrib] at h2
  unfold f at h1 h2 hdum
  rw [maskedGamma, sum_pairs_split, sum_eq_zero hdum, reduced]
  linarith

end FactorWidthTwoPptChannelCompositions.Gap
