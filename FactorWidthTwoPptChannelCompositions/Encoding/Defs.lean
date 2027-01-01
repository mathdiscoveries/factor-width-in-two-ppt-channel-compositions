/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Seed.Data
public import FactorWidthTwoPptChannelCompositions.Choi
public import Mathlib.Data.Matrix.Block
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # The triples of the encoding

Section 3.1 and Lemma 3.4 of the written proof. For a seed `S`, an order `n`, a real `n × n`
matrix `X̄`, reals `t, α', s` and a natural number `κ`, the outer triple `(Â, L̂, L̂)` and the inner
triple `(D̂, Ê, Ê)` are indexed by `Idx n S.m`, the main coordinates `(a, i)` (`inl`) and the
auxiliary coordinates `(a, i)'` (`inr`). `outerBase` and `innerBase` are the diagonal filters and
diagonal corrections of Lemma 3.4, and `finalOuter`, `finalInner` are the triples of order
`2 m n` after mixing with the completely depolarizing channel. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions

open Matrix

namespace Seed
variable (S : Seed)

/-- The entrywise absolute value `D = |E|` of the seed matrix `E`. -/
noncomputable def D : Matrix (Fin S.m) (Fin S.m) ℝ := Matrix.of fun u z => |(S.E u z : ℝ)|

/-- `L = (1 - δ) J + δ I`. -/
noncomputable def Lmat : Matrix (Fin S.m) (Fin S.m) ℝ :=
  Matrix.of fun u z => if u = z then 1 else 1 - (S.δ : ℝ)

/-- `A(t) = (t ^ a_uz)`, with integer exponents. -/
noncomputable def At (t : ℝ) : Matrix (Fin S.m) (Fin S.m) ℝ := Matrix.of fun u z => t ^ S.a u z

/-- The population `P(t) = A(t) D` of the seed product. -/
noncomputable def P (t : ℝ) : Matrix (Fin S.m) (Fin S.m) ℝ := S.At t * S.D

end Seed

/-- Main coordinates `(a, i)` (`inl`) and auxiliary coordinates `(a, i)'` (`inr`), `a` a block
and `i` a seed index. -/
abbrev Idx (n m : ℕ) : Type := (Fin n × Fin m) ⊕ (Fin n × Fin m)

/-- `Â = [[A', I], [0, I]]` with `A' = I_n ⊗ A(t) + s (J_n - I_n) ⊗ e_p e_pᵀ`. -/
noncomputable def encA (S : Seed) (n : ℕ) (t s : ℝ) : Matrix (Idx n S.m) (Idx n S.m) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun x y => if x.1 = y.1 then t ^ S.a x.2 y.2
      else if x.2 = S.p ∧ y.2 = S.p then s else 0) 1 0 1

/-- `L̂ = L' ⊕ I` with `L' = I_n ⊗ L + s (J_n - I_n) ⊗ e_p e_pᵀ`. -/
noncomputable def encL (S : Seed) (n : ℕ) (s : ℝ) : Matrix (Idx n S.m) (Idx n S.m) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun x y => if x.1 = y.1 then S.Lmat x.2 y.2
      else if x.2 = S.p ∧ y.2 = S.p then s else 0) 0 0 1

/-- The block-diagonal matrix `R = R¹ ⊕ … ⊕ Rⁿ` with
`R^a_ii = α' + [i = p] (2 s² X̄_aa - (n - 1) s²)` and `R^a_ij = κ P_ij(t)` for `i ≠ j`. -/
noncomputable def encR (S : Seed) (n : ℕ) (Xb : Matrix (Fin n) (Fin n) ℝ) (t α' s : ℝ) (κ : ℕ) :
    Matrix (Fin n × Fin S.m) (Fin n × Fin S.m) ℝ :=
  Matrix.of fun x y => if x.1 = y.1 then
      (if x.2 = y.2 then α' + (if x.2 = S.p then 2 * s ^ 2 * Xb x.1 x.1 - ((n : ℝ) - 1) * s ^ 2
        else 0) else (κ : ℝ) * S.P t x.2 y.2)
    else 0

/-- `D̂ = [[D', 0], [R, I]]` with `D' = I_n ⊗ D + s (J_n - I_n) ⊗ e_p e_pᵀ`. -/
noncomputable def encD (S : Seed) (n : ℕ) (Xb : Matrix (Fin n) (Fin n) ℝ) (t α' s : ℝ) (κ : ℕ) :
    Matrix (Idx n S.m) (Idx n S.m) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun x y => if x.1 = y.1 then S.D x.2 y.2
      else if x.2 = S.p ∧ y.2 = S.p then s else 0) 0 (encR S n Xb t α' s κ) 1

/-- `Ê = E' ⊕ I` with `E' = I_n ⊗ E + s (X̄ - dg X̄) ⊗ e_p e_pᵀ`. -/
noncomputable def encE (S : Seed) (n : ℕ) (Xb : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    Matrix (Idx n S.m) (Idx n S.m) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun x y => if x.1 = y.1 then (S.E x.2 y.2 : ℝ)
      else if x.2 = S.p ∧ y.2 = S.p then s * Xb x.1 y.1 else 0) 0 0 1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The column sum `c_j = ∑ i, M i j`. -/
def colSum (M : Matrix ι ι ℝ) (j : ι) : ℝ := ∑ i, M i j

/-- `f_j = ∑ i, g_i⁻² D_ij` (Lemma 3.4). -/
noncomputable def fVec (D : Matrix ι ι ℝ) (g : ι → ℝ) (j : ι) : ℝ := ∑ i, (g i)⁻¹ ^ 2 * D i j

/-- The outer triple of Lemma 3.4 before mixing: population `Â G² + Λ` and coherence
`G L̂ G + Λ`, with `Λ = diag(1 - c_j g_j²)`. -/
noncomputable def outerBase (Ah Lh : Matrix ι ι ℝ) (g : ι → ℝ) : Matrix ι ι ℝ × Matrix ι ι ℝ :=
  (Ah * diagonal (fun j => g j ^ 2) + diagonal (fun j => 1 - colSum Ah j * g j ^ 2),
    diagonal g * Lh * diagonal g + diagonal (fun j => 1 - colSum Ah j * g j ^ 2))

/-- The inner triple of Lemma 3.4 before mixing: population `G⁻² D̂ G'² + Λ'` and coherence
`G⁻¹ G' Ê G' G⁻¹ + Λ'`, with `Λ' = diag(1 - f_j g'_j²)`. -/
noncomputable def innerBase (Dh Eh : Matrix ι ι ℝ) (g g' : ι → ℝ) : Matrix ι ι ℝ × Matrix ι ι ℝ :=
  (diagonal (fun i => (g i)⁻¹ ^ 2) * Dh * diagonal (fun j => g' j ^ 2) +
      diagonal (fun j => 1 - fVec Dh g j * g' j ^ 2),
    diagonal (fun i => (g i)⁻¹ * g' i) * Eh * diagonal (fun i => (g i)⁻¹ * g' i) +
      diagonal (fun j => 1 - fVec Dh g j * g' j ^ 2))

/-- The numbering of `Idx n m` by `Fin (2 * m * n)`: the main coordinate `(a, i)` is `a m + i`,
the auxiliary coordinate `(a, i)'` is `n m + a m + i`. -/
def idxEquiv (n m : ℕ) : Idx n m ≃ Fin (2 * m * n) :=
  ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv).trans
    (finCongr (by ring))

/-- The first channel triple `(A₁, B₁, B₁)` of Lemma 3.4, of order `2 m n`. -/
noncomputable def finalOuter (S : Seed) (n : ℕ) (t s : ℝ) (g : Idx n S.m → ℝ) (ε : ℝ) :
    DOCTriple (2 * S.m * n) :=
  let e := idxEquiv n S.m
  let O := outerBase (encA S n t s) (encL S n s) g
  mixDelta (2 * S.m * n) ε
    ⟨O.1.submatrix e.symm e.symm, O.2.submatrix e.symm e.symm, O.2.submatrix e.symm e.symm⟩

/-- The second channel triple `(A₂, B₂, B₂)` of Lemma 3.4, of order `2 m n`. -/
noncomputable def finalInner (S : Seed) (n : ℕ) (Xb : Matrix (Fin n) (Fin n) ℝ) (t α' s : ℝ)
    (κ : ℕ) (g g' : Idx n S.m → ℝ) (ε : ℝ) : DOCTriple (2 * S.m * n) :=
  let e := idxEquiv n S.m
  let I := innerBase (encD S n Xb t α' s κ) (encE S n Xb s) g g'
  mixDelta (2 * S.m * n) ε
    ⟨I.1.submatrix e.symm e.symm, I.2.submatrix e.symm e.symm, I.2.submatrix e.symm e.symm⟩

/-- The properties of the two channel triples `T₁`, `T₂` of order `2 m n` used in Theorems A
and C: real DOC triples with equal coherences, strictly PPT channels, an entanglement-breaking
composition, coherences of factor width at most `m`, a column-stochastic composite population, the
upper bound of the TCP width by `max k m` when `X̄ ∈ FW_k` and `k ≥ 2`, and, when the composition
is in `TCP^k` with `k ≥ 1`, a matrix of `FW_k` within `err` of `X̄` in every entry. -/
def EncodingProps (m n : ℕ) (Xb : Matrix (Fin n) (Fin n) ℝ) (err : ℝ)
    (T₁ T₂ : DOCTriple (2 * m * n)) : Prop :=
  T₁.IsRealDOC ∧ T₂.IsRealDOC ∧ T₁.C = T₁.B ∧ T₂.C = T₂.B ∧
    IsChannel (docMap T₁) ∧ IsChannel (docMap T₂) ∧
    IsStrictPPT (docMap T₁) ∧ IsStrictPPT (docMap T₂) ∧
    IsEntanglementBreaking (docMap (T₁.comp T₂)) ∧
    fw T₁.B ≤ m ∧ fw T₂.B ≤ m ∧ fw (T₁.comp T₂).B ≤ m ∧ fw (T₁.comp T₂).C ≤ m ∧
    (∀ j, ∑ i, (T₁.comp T₂).A i j = 1) ∧
    (∀ k : ℕ, 2 ≤ k → Xb ∈ FW n k → InTCP (max k m) (T₁.comp T₂)) ∧
    (∀ k : ℕ, 1 ≤ k → InTCP k (T₁.comp T₂) →
      ∃ Xh ∈ FW n k, ∀ a b, |Xh a b - Xb a b| ≤ err)

end FactorWidthTwoPptChannelCompositions
