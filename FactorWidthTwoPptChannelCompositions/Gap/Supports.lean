/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Gap.Scale

/-! # Appendix B, support counting and copy signs

The first mask lists pairs completed by the support and the second lists
included clause coordinates. All other pairs contribute one square each. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.Gap
open Finset

/-- The actual support obtained by restricting a predicate to the coordinate range. -/
def coordSet (m : ℕ) (P : ℕ → Prop) [DecidablePred P] : Finset (Fin (25 * m + 1)) :=
  univ.filter fun x => P x.val

/-- A support meeting all pairs and containing zero, classified by its extra coordinates. -/
def Classified (m : ℕ) (P : ℕ → Prop) (D B : Finset ℕ) : Prop :=
  P 0 ∧ D ⊆ range (12 * m) ∧ B ⊆ range m ∧
  (∀ j < 12 * m, (P (2 * j + 1) ∨ P (2 * j + 2)) ∧
    (j ∈ D ↔ P (2 * j + 1) ∧ P (2 * j + 2))) ∧
  (∀ c < m, c ∈ B ↔ P (24 * m + 1 + c))

theorem classified_card (m : ℕ) (P : ℕ → Prop) [DecidablePred P] (D B : Finset ℕ)
    (h : Classified m P D B) :
    (coordSet m P).card = 12 * m + 1 + (D.card + B.card) := by
  obtain ⟨h0, hd, hb, hp, hc⟩ := h
  have count (s t : Finset ℕ) (hs : s ⊆ t) :
      ∑ j ∈ t, (if j ∈ s then 1 else 0 : ℕ) = s.card := by
    rw [← card_filter, show t.filter (· ∈ s) = s by ext; simp; grind]
  let f : ℕ → ℕ := fun x => if P x then 1 else 0
  have e : ∑ j ∈ range (12 * m), pairSum f j =
      ∑ j ∈ range (12 * m), (1 + if j ∈ D then 1 else 0 : ℕ) := by
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨h1, h2⟩ := hp j (mem_range.mp hj)
    simp only [pairSum, f, h2]
    split_ifs <;> first | rfl | tauto
  have b : ∑ c ∈ range m, f (24 * m + 1 + c) = B.card := by
    rw [← count _ _ hb]
    exact sum_congr rfl fun c h => by simp [f, hc c (mem_range.mp h)]
  rw [sum_add_distrib, count _ _ hd, sum_const, card_range, smul_eq_mul, mul_one] at e
  rw [coordSet, card_fin_filter]
  change ∑ x ∈ range (25 * m + 1), f x = _
  rw [show 25 * m + 1 = 2 * (12 * m) + 1 + m by ring, sum_range_pairs,
    show 2 * (12 * m) = 24 * m by ring, e, b, show f 0 = 1 by simp [f, h0]]
  omega

/-- Charge a square unless the corresponding term has been deleted. -/
def cost (D : Finset ℕ) (j : ℕ) (x : ℝ) : ℝ := if j ∈ D then 0 else x ^ 2

theorem cost_nonneg (D : Finset ℕ) (j : ℕ) (x : ℝ) : 0 ≤ cost D j x := by
  unfold cost; split <;> positivity

theorem cost_anti {D D' : Finset ℕ} (h : D ⊆ D') (j : ℕ) (x : ℝ) :
    cost D' j x ≤ cost D j x := by
  by_cases hj : j ∈ D
  · simp [cost, hj, h hj]
  · simp only [cost, ite_eq_right hj]; split <;> simp [sq_nonneg]

variable (L : List (ℕ × Bool))
local notation "M" => (L.length / 3)

/-- Γ after choosing the best copy signs for fixed w and masks. -/
def maskedGamma (D B : Finset ℕ) (w : ℕ × ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (12 * M), cost D j (1 - |w (pairIdx L M (2 * j + 1))|) +
    ∑ c ∈ range M, cost B c (cRow L c w)

theorem maskedGamma_empty (w) : maskedGamma L ∅ ∅ w = gammaObj L M w := by
  simp [maskedGamma, cost, gammaObj]

theorem residual_split (P : ℕ → Prop) [DecidablePred P] (h0 : P 0) (w : ℕ × ℕ → ℝ) :
    residual L (coordSet M P) w =
      (∑ j ∈ range (12 * M),
        ((if P (2 * j + 1) then 0 else (1 + w (pairIdx L M (2 * j + 1))) ^ 2) +
         (if P (2 * j + 2) then 0 else (1 - w (pairIdx L M (2 * j + 1))) ^ 2))) +
      ∑ c ∈ range M, if P (24 * M + 1 + c) then 0 else cRow L c w ^ 2 := by
  let f := fun x => if P x then (0 : ℝ) else fVec L M 1 w x ^ 2
  have e : residual L (coordSet M P) w = ∑ x ∈ range (25 * M + 1), f x := by
    rw [residual, sum_filter, ← Fin.sum_univ_eq_sum_range]
    simp [coordSet, f]
  rw [e, show 25 * M + 1 = 2 * (12 * M) + 1 + M by ring, sum_range_pairs,
    show 2 * (12 * M) = 24 * M by ring, show f 0 = 0 by simp [f, h0], zero_add]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    obtain ⟨h1,h2⟩ := fVec_pair L 1 w j (mem_range.mp hj)
    simp only [pairSum, f, h1, h2]
  · refine sum_congr rfl fun c hc => ?_
    simp only [f, fVec_clause L 1 w c (mem_range.mp hc), cRow]

theorem best_sign_le (P : ℕ → Prop) [DecidablePred P] (D B : Finset ℕ)
    (h : Classified M P D B) (w : ℕ × ℕ → ℝ) :
    maskedGamma L D B w ≤ residual L (coordSet M P) w := by
  rw [residual_split L P h.1, maskedGamma]
  apply add_le_add
  · refine sum_le_sum fun j hj => ?_
    obtain ⟨h1, h2⟩ := h.2.2.2.1 j (mem_range.mp hj)
    set x := w (pairIdx L M (2 * j + 1))
    simp only [cost, h2]
    split_ifs <;> first | tauto |
      nlinarith [abs_sq_le x 1 (Or.inl rfl), abs_sq_le x (-1) (Or.inr rfl)]
  · exact le_of_eq (sum_congr rfl fun c hc => by simp [cost, h.2.2.2.2 c (mem_range.mp hc)])

/-- Choose the included coordinate in each incomplete pair independently. -/
noncomputable def chooseCoords (D B : Finset ℕ) (w : ℕ × ℕ → ℝ) (x : ℕ) : Prop :=
  if x = 0 then True else if x ≤ 24 * M then
    let j := (x - 1) / 2
    j ∈ D ∨ (x % 2 = 1 ↔ 0 ≤ w (pairIdx L M (2 * j + 1)))
  else x - (24 * M + 1) ∈ B

theorem best_sign_exists (D B : Finset ℕ) (hd : D ⊆ range (12 * M)) (hb : B ⊆ range M)
    (w : ℕ × ℕ → ℝ) :
    ∃ S : Finset (Fin (25 * M + 1)), 0 ∈ S ∧ S.card = 12 * M + 1 + (D.card + B.card) ∧
      (∀ j (hj : j < 12 * M), (⟨2 * j + 1, by omega⟩ : Fin (25 * M + 1)) ∈ S ∨
        (⟨2 * j + 2, by omega⟩ : Fin (25 * M + 1)) ∈ S) ∧
      residual L S w = maskedGamma L D B w := by
  classical
  let P := chooseCoords L D B w
  have h0 : P 0 := by simp [P, chooseCoords]
  have hp (j) (hj : j < 12 * M) :
      (P (2 * j + 1) ↔ j ∈ D ∨ 0 ≤ w (pairIdx L M (2 * j + 1))) ∧
      (P (2 * j + 2) ↔ j ∈ D ∨ ¬0 ≤ w (pairIdx L M (2 * j + 1))) := by
    simp [P, chooseCoords, show 2 * j + 1 ≤ 24 * M by omega, show 2 * j + 2 ≤ 24 * M by omega,
      show (2 * j + 1) % 2 = 1 by omega, show (2 * j + 2) % 2 = 0 by omega,
      show (2 * j + 1) / 2 = j by omega]
  have hc (c : ℕ) : P (24 * M + 1 + c) ↔ c ∈ B := by
    simp [P, chooseCoords, show ¬24 * M + 1 + c ≤ 24 * M by omega]
  have h : Classified M P D B := by
    refine ⟨h0, hd, hb, fun j hj => ?_, fun c _ => (hc c).symm⟩
    rw [(hp j hj).1, (hp j hj).2]
    tauto
  refine ⟨coordSet M P, by simp [coordSet, h0], classified_card M P D B h, fun j hj => ?_, ?_⟩
  · simpa [coordSet] using (h.2.2.2.1 j hj).1
  rw [residual_split L P h0, maskedGamma]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    obtain ⟨h1,h2⟩ := hp j (mem_range.mp hj)
    set x := w (pairIdx L M (2 * j + 1))
    by_cases hx : 0 ≤ x
    · simp [h1,h2,hx,abs_of_nonneg hx,cost]
    · simp [h1,h2,hx,abs_of_neg (lt_of_not_ge hx),cost]
  · exact sum_congr rfl fun c _ => by simp [hc, cost]

end FactorWidthTwoPptChannelCompositions.Gap
