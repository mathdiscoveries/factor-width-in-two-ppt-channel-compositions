/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.PSDCone
public import Mathlib.Analysis.Complex.Basic

/-! # The seed

Section 2 of the written proof builds a fixed object, the seed. Sections 3 and 5 use only the
properties collected in the structure `Seed`: an order `m ≥ 3`; exponents `a u z ∈ {-1, 0, 1}`,
antisymmetric and zero where the rational symmetric positive definite matrix `E` is nonzero; the
table `h u v`, the least `a u z` over the `z` with `E z v ≠ 0`; a rational `δ ∈ (0, 1)`; the real
`α > 0` with `Q = V_δ + α I` in the cone `𝒦` of sums of `z zᵀ` with admissible supports; and the
supporting functional `W` with coordinate `p` of Lemma 2.8, properties (W1)–(W4). -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions

open Matrix
open scoped ComplexOrder

/-- A set `S` of indices is admissible for the integer table `h` when there are integers `q` with
`h u v ≤ q u - q v` for all distinct `u, v ∈ S` (Section 2.7 of the written proof). -/
def Admissible {m : ℕ} (h : Fin m → Fin m → ℤ) (S : Set (Fin m)) : Prop :=
  ∃ q : Fin m → ℤ, ∀ u ∈ S, ∀ v ∈ S, u ≠ v → h u v ≤ q u - q v

/-- The coherence matrix `V_δ` of the product of the two seed triples (Section 2.6): its diagonal
entries are the column sums `∑ z, |E z u|` and its entry `(u, v)` with `u ≠ v` is
`2 (1 - δ) E u v`. -/
noncomputable def seedV {m : ℕ} (E : Matrix (Fin m) (Fin m) ℚ) (δ : ℚ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun u v => if u = v then ∑ z, |(E z u : ℝ)| else 2 * (1 - (δ : ℝ)) * (E u v : ℝ)

/-- The seed of Section 2 of the written proof, through the properties that Sections 3 and 5 use.
`W` is real; `(W1)` and `(W4)` are stated for complex vectors `z`, with `W` acting on them
through the inclusion `ℝ → ℂ`. -/
structure Seed where
  /-- The order `m = |Ω|`. -/
  m : ℕ
  three_le : 3 ≤ m
  /-- The exponents `a u z`. -/
  a : Fin m → Fin m → ℤ
  a_abs : ∀ u z, |a u z| ≤ 1
  a_anti : ∀ u z, a z u = -a u z
  /-- The rational coherence matrix `E` of the inner seed triple. -/
  E : Matrix (Fin m) (Fin m) ℚ
  E_symm : ∀ u z, E z u = E u z
  E_posDef : (E.map ((↑) : ℚ → ℝ)).PosDef
  a_eq_zero : ∀ u z, E u z ≠ 0 → a u z = 0
  /-- The table `h u v = min {a u z : E z v ≠ 0}`. -/
  h : Fin m → Fin m → ℤ
  h_le : ∀ u v z, E z v ≠ 0 → h u v ≤ a u z
  h_attained : ∀ u v, ∃ z, E z v ≠ 0 ∧ a u z = h u v
  /-- The rational parameter `δ` of `L = (1 - δ) J + δ I`. -/
  δ : ℚ
  δ_pos : 0 < δ
  δ_lt_one : δ < 1
  /-- The diagonal shift `α` of Lemma 2.8, there the least `a ≥ 0` with `V_δ + a I` in `𝒦`. -/
  α : ℝ
  α_pos : 0 < α
  /-- `Q = V_δ + α I` lies in the cone `𝒦`. -/
  Q_mem : seedV E δ + α • (1 : Matrix (Fin m) (Fin m) ℝ) ∈ supportCone {S | Admissible h S}
  /-- The coordinate `p` of Lemma 2.8. -/
  p : Fin m
  /-- The supporting functional `W` of Lemma 2.8. -/
  W : Matrix (Fin m) (Fin m) ℝ
  W_symm : ∀ u v, W v u = W u v
  W1 : ∀ z : Fin m → ℂ, Admissible h {u | z u ≠ 0} →
    0 ≤ (star z ⬝ᵥ (W.map ((↑) : ℝ → ℂ)) *ᵥ z).re
  W2 : (W * (seedV E δ + α • (1 : Matrix (Fin m) (Fin m) ℝ))).trace = 0
  W3 : W p p = 1 ∧ ∀ u, 0 ≤ W u u
  W4 : ∀ z : Fin m → ℂ, Admissible h (insert p {u | z u ≠ 0}) →
    ‖((W.map ((↑) : ℝ → ℂ)) *ᵥ z) p‖ ^ 2 ≤ (star z ⬝ᵥ (W.map ((↑) : ℝ → ℂ)) *ᵥ z).re

/-- The data of Section 2 before the shift `α` and the boundary matrix `Q = V_δ + α I` of
Lemma 2.8 are chosen: everything of a `Seed` up to `δ`, and a symmetric `H` (the matrix `H̃` of
Section 2.8) with `zᵀ H z ≥ 0` for every real `z` with admissible support and `Tr(H V_δ) < 0`. -/
structure PreSeed where
  /-- The order. -/
  m : ℕ
  three_le : 3 ≤ m
  /-- The exponents. -/
  a : Fin m → Fin m → ℤ
  a_abs : ∀ u z, |a u z| ≤ 1
  a_anti : ∀ u z, a z u = -a u z
  /-- The rational coherence matrix. -/
  E : Matrix (Fin m) (Fin m) ℚ
  E_symm : ∀ u z, E z u = E u z
  E_posDef : (E.map ((↑) : ℚ → ℝ)).PosDef
  a_eq_zero : ∀ u z, E u z ≠ 0 → a u z = 0
  /-- The table `h`. -/
  h : Fin m → Fin m → ℤ
  h_le : ∀ u v z, E z v ≠ 0 → h u v ≤ a u z
  h_attained : ∀ u v, ∃ z, E z v ≠ 0 ∧ a u z = h u v
  /-- The parameter `δ`. -/
  δ : ℚ
  δ_pos : 0 < δ
  δ_lt_one : δ < 1
  /-- The matrix `H̃`. -/
  H : Matrix (Fin m) (Fin m) ℝ
  H_symm : ∀ u v, H v u = H u v
  H_nonneg : ∀ z : Fin m → ℝ, Admissible h {u | z u ≠ 0} → 0 ≤ z ⬝ᵥ H *ᵥ z
  H_neg : (H * seedV E δ).trace < 0

end FactorWidthTwoPptChannelCompositions
