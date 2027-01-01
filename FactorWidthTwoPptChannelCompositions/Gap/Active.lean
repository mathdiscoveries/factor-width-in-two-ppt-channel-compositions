/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Gap.Normal

/-! # Active variables of Appendix B

Restrict the reduced objective to the variables actually occurring in slots and to
the global coordinate when present. At zero budget every active coordinate has
at least one slot, so the normal equations are nonsingular. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.Gap.Normal
open Finset Matrix
noncomputable section

variable (L : List (ℕ × Bool))
local notation "M" => (L.length / 3)

/-- Coordinate label of a variable or global pair. -/
def label (j : ℕ) := pairIdx L M (2 * j + 1)

/-- Distinct labels of the first four copies per clause, before deletions. -/
def active := (range (4 * (L.length / 3))).image (label L)

/-- A coordinate row on the active variables. -/
def unitRow (i : ℕ × ℕ) : ↥(active L) → ℝ := fun a => if a.val = i then 1 else 0

/-- Clause with its private coordinates eliminated. -/
def clause (c : ℕ) : ↥(active L) → ℝ :=
  (∑ j ∈ range 3, (slotSgn L (3 * c + j) : ℝ) • unitRow L (0, slotVar L (3 * c + j))) +
    unitRow L (1, 0)

theorem unit_dot (i : ↥(active L)) (w : ↥(active L) → ℝ) : unitRow L i.val ⬝ᵥ w = w i := by
  unfold dotProduct
  rw [sum_eq_single i]
  · simp [unitRow]
  · intro a _ ha
    simp [unitRow, show a.val ≠ i.val from fun e => ha (Subtype.ext e)]
  · simp

theorem clause_dot (c : ℕ) (hc : c < M) (w : ℕ × ℕ → ℝ) :
    clause L c ⬝ᵥ (fun a => w a.val) = rRow L c w := by
  have hu (j : ℕ) (hj : j < 4 * M) :
      unitRow L (label L j) ⬝ᵥ (fun a => w a.val) = w (label L j) :=
    unit_dot L ⟨_, mem_image_of_mem (label L) (mem_range.mpr hj)⟩ (fun a => w a.val)
  simp only [clause, add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, rRow]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    have h := mem_range.mp hj
    rw [← pairIdx_slot L M (3 * c + j) (by omega)]
    exact congrArg (_ * ·) (hu (3*c+j) (by omega))
  · rw [← pairIdx_g L M c hc]
    exact hu (3*M+c) (by omega)

variable (D B : Finset ℕ) (σ : ℕ × ℕ → ℝ) (s : ℕ → ℝ)

/-- Every vector on the active labels extends to the ambient coordinate type. -/
theorem active_range (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    Set.range (reduced L D B σ s) =
    Set.range (obj ((range (4 * M)).filter (· ∉ D)) ((range M).filter (· ∉ B))
      (unitRow L ∘ label L) (clause L) (σ ∘ label L) s) := by
  let f := obj ((range (4 * M)).filter (· ∉ D)) ((range M).filter (· ∉ B))
      (unitRow L ∘ label L) (clause L) (σ ∘ label L) s
  have eq (w : ℕ × ℕ → ℝ) : reduced L D B σ s w = f (fun a => w a.val) := by
    simp only [reduced, f, obj, sum_filter, Function.comp_apply, cost, ite_not]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      have hu : unitRow L (label L j) ⬝ᵥ (fun a => w a.val) = w (label L j) :=
        unit_dot L ⟨_, mem_image_of_mem (label L) hj⟩ (fun a => w a.val)
      rw [hu]
      unfold label
      split
      · rfl
      rcases hσ (pairIdx L M (2*j+1)) with h|h <;> rw [h] <;> ring
    · congr 1
      exact sum_congr rfl fun c hc => by rw [clause_dot L c (mem_range.mp hc)]
  ext y
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨_, (eq w).symm⟩
  rintro ⟨v, rfl⟩
  refine ⟨fun i => if h : i ∈ active L then v ⟨i, h⟩ else 0, ?_⟩
  rw [eq]
  simp [f]

theorem active_pos (V : Finset ℕ) :
    (gram (range (4 * M)) V (unitRow L ∘ label L) (clause L)).PosDef := by
  apply gram_pos
  intro w hw
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  obtain ⟨j, hj, he⟩ := mem_image.mp i.property
  left
  refine ⟨j, hj, ?_⟩
  rw [Function.comp_apply, he, unit_dot]
  exact hi

/-- In the one-deletion check a missing slot has a surviving clause.
Its other three slots still constrain their own coordinates. -/
theorem one_deletion_pos (h : D.card + B.card ≤ 1) :
    (gram ((range (4 * M)).filter (· ∉ D)) ((range M).filter (· ∉ B))
      (unitRow L ∘ label L) (clause L)).PosDef := by
  apply gram_pos
  intro w hw
  by_cases hp : ∃ j ∈ (range (4 * M)).filter (· ∉ D), (unitRow L ∘ label L) j ⬝ᵥ w ≠ 0
  · exact Or.inl hp
  right
  push Not at hp
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  obtain ⟨j, hj, he⟩ := mem_image.mp i.property
  let u := fun k => unitRow L (label L k) ⬝ᵥ w
  have hj' : u j ≠ 0 := by
    unfold u
    rw [he, unit_dot]
    exact hi
  have hd : j ∈ D := by
    by_contra hn
    exact hj' (hp j (mem_filter.mpr ⟨hj, hn⟩))
  have hb : B = ∅ := card_eq_zero.mp (by have := card_pos.mpr ⟨j, hd⟩; omega)
  have hz (k : ℕ) (hk : k < 4 * M) (hne : k ≠ j) : u k = 0 :=
    hp k (mem_filter.mpr ⟨mem_range.mpr hk, fun h' =>
      hne (card_le_one.mp (by omega : D.card ≤ 1) k h' j hd)⟩)
  have eq (c : ℕ) (hc : c < M) : clause L c ⬝ᵥ w =
      (∑ t ∈ range 3, (slotSgn L (3*c+t) : ℝ) * u (3*c+t)) + u (3*M+c) := by
    simp only [clause, add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
    congr 1
    · refine sum_congr rfl fun t ht => ?_
      have := mem_range.mp ht
      simp only [u, label, pairIdx_slot L M (3*c+t) (by omega)]
    · simp only [u, label, pairIdx_g L M c hc]
  have hjm := mem_range.mp hj
  by_cases hlt : j < 3 * M
  · let c := j / 3
    have hc : c < M := by unfold c; omega
    have hdiv : 3*c + j%3 = j := by unfold c; omega
    refine ⟨c, by simp [hb, hc], ?_⟩
    rw [eq c hc, hz (3*M+c) (by omega) (by omega), add_zero, sum_eq_single (j%3)]
    · rw [hdiv]
      apply mul_ne_zero _ hj'
      rcases slotSgn_cases L j with he' | he' <;> simp [he']
    · intro t ht ht'
      have := mem_range.mp ht
      rw [hz _ (by omega) (by omega), mul_zero]
    · simp [Nat.mod_lt j (by decide : 0 < 3)]
  · let c := j - 3*M
    have hc : c < M := by unfold c; omega
    have hdiv : 3*M+c = j := by unfold c; omega
    refine ⟨c, by simp [hb, hc], ?_⟩
    rw [eq c hc, hdiv, sum_eq_zero, zero_add]
    · exact hj'
    intro t ht
    have := mem_range.mp ht
    rw [hz _ (by omega) (by omega), mul_zero]

theorem active_min (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    let U := range (4 * M)
    let V := range M
    let A := gram U V (unitRow L ∘ label L) (clause L)
    let b := rhs U V (unitRow L ∘ label L) (clause L) (σ ∘ label L) s
    IsLeast (Set.range (reduced L ∅ ∅ σ s)) (offset U V (σ ∘ label L) s - b ⬝ᵥ (A⁻¹ *ᵥ b)) := by
  rw [active_range L ∅ ∅ σ s hσ]
  simp only [notMem_empty, not_false_eq_true, filter_true]
  exact inverse_min _ _ _ _ _ _ (isUnit_iff_ne_zero.mpr (active_pos L _).det_pos.ne')

end
end FactorWidthTwoPptChannelCompositions.Gap.Normal
