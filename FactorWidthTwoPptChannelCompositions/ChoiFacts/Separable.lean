/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.ChoiFacts.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Choi matrices of TCP triples are separable

Lemma 1.4(a) of the written proof. For signs `ε : Fin d → Bool` (read as `±1`), the sum over all
`ε` of `ε_i ε_k ε_j ε_l` is `2^d` when `i = k ∧ j = l`, `i = j ∧ k = l` or `i = l ∧ k = j`, and
`0` otherwise. Hence for every triple `T` that is a finite sum of atoms (the condition `InTCP k T`
for some `k`), the Choi matrix of `docMap T` is the sum, over the atoms `a(x, y)` and the sign
vectors `ε`, of the matrices `w w*` with `w (i, k) = 2^(-d/2) ε_i y_i ε_k x_k`. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions
namespace ChoiFacts

open Matrix

/-- The sign `1` for `true` and `-1` for `false`, as a complex number. -/
def sg (b : Bool) : ℂ := if b then 1 else -1

/-- The signs are real; used to conjugate the product vectors in the proof of Lemma 1.4(a) of
the written proof. -/
theorem star_sg (b : Bool) : star (sg b) = sg b := by
  cases b <;> simp [sg]

/-- The sum of `ε_i ε_k ε_j ε_l` over all sign vectors `ε`, which gives their average in the proof
of Lemma 1.4(a) of the written proof. -/
theorem sum_sg_four {d : ℕ} (i k j l : Fin d) :
    ∑ ε : Fin d → Bool, sg (ε i) * sg (ε k) * sg (ε j) * sg (ε l) =
      if (i = k ∧ j = l) ∨ (i = j ∧ k = l) ∨ (i = l ∧ k = j) then (2 : ℂ) ^ d else 0 := by
  set g : Fin d → Bool → ℂ := fun m b => (if m = i then sg b else 1) *
    (if m = k then sg b else 1) * (if m = j then sg b else 1) * (if m = l then sg b else 1)
    with hg
  have h1 : ∀ ε : Fin d → Bool, sg (ε i) * sg (ε k) * sg (ε j) * sg (ε l) =
      ∏ m, g m (ε m) := by
    intro ε
    simp only [hg, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [h1]
  rw [← Fintype.prod_sum]
  have h2 : ∀ m, ∑ b, g m b = 1 + g m false := by
    intro m; rw [Fintype.sum_bool]; congr 1; simp [hg, sg]
  simp_rw [h2]
  split_ifs with hp
  · have h3 : ∀ m, g m false = 1 := by
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> intro m <;>
        simp only [hg, sg] <;> split_ifs <;> norm_num
    simp only [h3]
    norm_num
  · obtain ⟨m, hm⟩ : ∃ m, g m false = -1 := by
      simp only [not_or, not_and] at hp
      obtain ⟨hp1, hp2, hp3⟩ := hp
      by_cases hik : i = k
      · subst hik
        have hjl : j ≠ l := hp1 rfl
        refine ⟨j, ?_⟩
        by_cases hij : j = i
        · subst hij; simp [hg, sg, hjl]
        · simp [hg, sg, hij, hjl]
      · by_cases hij : i = j
        · subst hij
          have hkl : k ≠ l := hp2 rfl
          exact ⟨k, by simp [hg, sg, Ne.symm hik, hkl]⟩
        · by_cases hil : i = l
          · subst hil
            have hkj : k ≠ j := hp3 rfl
            exact ⟨k, by simp [hg, sg, Ne.symm hik, hkj]⟩
          · exact ⟨i, by simp [hg, sg, hik, hij, hil]⟩
    exact Finset.prod_eq_zero (Finset.mem_univ m) (by rw [hm]; ring)

/-- The entries of the Choi matrix of a sum of atoms, with the sign averages of the proof of
Lemma 1.4(a) of the written proof. -/
theorem choiR_entry_of_atoms {d r : ℕ} (T : DOCTriple d) (x y : Fin r → Fin d → ℂ)
    (hA : ∀ i j, T.A i j = ∑ s, ‖x s i‖ ^ 2 * ‖y s j‖ ^ 2)
    (hB : ∀ i j, (T.B i j : ℂ) = ∑ s, x s i * y s i * star (x s j * y s j))
    (hC : ∀ i j, (T.C i j : ℂ) = ∑ s, x s i * star (y s i) * star (x s j * star (y s j)))
    (i k j l : Fin d) :
    (choiR T (i, k) (j, l) : ℂ) = ∑ s, if (i = k ∧ j = l) ∨ (i = j ∧ k = l) ∨ (i = l ∧ k = j)
      then y s i * x s k * star (y s j * x s l) else 0 := by
  by_cases hp : (i = k ∧ j = l) ∨ (i = j ∧ k = l) ∨ (i = l ∧ k = j)
  · simp only [hp, ite_true]
    simp only [choiR, Matrix.of_apply]
    by_cases hkl : k = l
    · subst hkl
      have hij : i = j := by
        rcases hp with ⟨h1, h2⟩ | ⟨h1, -⟩ | ⟨h1, h2⟩
        · exact h1.trans h2.symm
        · exact h1
        · exact h1.trans h2
      subst hij
      simp only [ite_true, hA, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Complex.star_def, Complex.mul_conj']
      push_cast [norm_mul]
      ring
    · simp only [hkl, ite_false]
      by_cases h1 : i = k ∧ j = l
      · obtain ⟨rfl, rfl⟩ := h1
        have hn : ¬ (i = j ∧ j = i) := fun h => hkl h.1
        simp only [and_self, ite_true, hn, ite_false, add_zero, hB]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [star_mul']; ring
      · have h2 : i = l ∧ j = k := by
          rcases hp with h | ⟨-, h⟩ | ⟨h3, h4⟩
          · exact absurd h h1
          · exact absurd h hkl
          · exact ⟨h3, h4.symm⟩
        obtain ⟨rfl, rfl⟩ := h2
        simp only [h1, ite_false, and_self, ite_true, zero_add, hC]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [star_mul', star_star]
        ring
  · simp only [hp, ite_false, Finset.sum_const_zero, Complex.ofReal_eq_zero]
    simp only [not_or, not_and] at hp
    obtain ⟨hp1, hp2, hp3⟩ := hp
    simp only [choiR, Matrix.of_apply]
    by_cases hkl : k = l
    · subst hkl
      have hij : i ≠ j := fun h => hp2 h rfl
      simp [hij]
    · have e1 : ¬ (i = k ∧ j = l) := fun h => hp1 h.1 h.2
      have e2 : ¬ (i = l ∧ j = k) := fun h => hp3 h.1 h.2.symm
      simp [hkl, e1, e2]

/-- Lemma 1.4(a) of the written proof, for a triple given by atoms `a(x_s, y_s)` with no bound
on their widths. -/
theorem isEntanglementBreaking_of_atoms {d r : ℕ} (T : DOCTriple d) (x y : Fin r → Fin d → ℂ)
    (hA : ∀ i j, T.A i j = ∑ s, ‖x s i‖ ^ 2 * ‖y s j‖ ^ 2)
    (hB : ∀ i j, (T.B i j : ℂ) = ∑ s, x s i * y s i * star (x s j * y s j))
    (hC : ∀ i j, (T.C i j : ℂ) = ∑ s, x s i * star (y s i) * star (x s j * star (y s j))) :
    IsEntanglementBreaking (docMap T) := by
  let e := Fintype.equivFin (Fin r × (Fin d → Bool))
  set c : ℝ := Real.sqrt ((2 : ℝ) ^ d)⁻¹ with hcdef
  have hc : c * c = ((2 : ℝ) ^ d)⁻¹ := Real.mul_self_sqrt (by positivity)
  have hcs : star (c : ℂ) = c := Complex.conj_ofReal c
  let G : Fin r × (Fin d → Bool) → Fin d × Fin d → ℂ := fun q p =>
    (c : ℂ) * sg (q.2 p.1) * y q.1 p.1 * (sg (q.2 p.2) * x q.1 p.2)
  refine ⟨Fintype.card (Fin r × (Fin d → Bool)),
    fun t i => (c : ℂ) * sg ((e.symm t).2 i) * y (e.symm t).1 i,
    fun t k => sg ((e.symm t).2 k) * x (e.symm t).1 k, ?_⟩
  rw [e.symm.sum_comp (fun q => vecMulVec (G q) (star (G q))), choi_docMap_eq]
  ext ⟨i, k⟩ ⟨j, l⟩
  rw [Matrix.map_apply, choiR_entry_of_atoms T x y hA hB hC, Matrix.sum_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hterm : ∀ ε : Fin d → Bool,
      vecMulVec (G (s, ε)) (star (G (s, ε))) (i, k) (j, l) =
        ((c * c : ℝ) : ℂ) * (y s i * x s k * star (y s j * x s l)) *
          (sg (ε i) * sg (ε k) * sg (ε j) * sg (ε l)) := by
    intro ε
    simp only [vecMulVec_apply, Pi.star_apply, G, star_mul', star_sg, hcs]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun ε _ => hterm ε, ← Finset.mul_sum, sum_sg_four,
    hc]
  split_ifs
  · push_cast
    field_simp
  · simp

end ChoiFacts
end FactorWidthTwoPptChannelCompositions
