/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.List.FinRange

/-! # Factor width in compositions of two PPT DOC channels

The statements to be proved and the definitions used in them: factor width, real
diagonal-orthogonal covariant (DOC) maps given by triples of real matrices, Choi matrices, channels,
PPT, strict PPT, entanglement breaking, TCP width, bit strings of inputs, NP-hardness of promise
problems, and one published result, Håstad's theorem on E3-SAT, which the NP-hardness theorems
assume. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions

open Matrix
open scoped ENNReal ComplexOrder

/-! ## Factor width

`FW n k` is the cone of the real `n × n` matrices that are finite sums of matrices `v vᵀ`, each
with a real vector `v` that has at most `k` nonzero coordinates. The empty sum is `0`, so `FW n 0`
is `{0}`. -/

/-- The cone `FW_k` of `n × n` real matrices: finite sums `∑ s, v_s v_sᵀ` of real vectors `v_s`,
each with at most `k` nonzero coordinates. -/
def FW (n k : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | ∃ (r : ℕ) (v : Fin r → Fin n → ℝ),
    (∀ s, (Finset.univ.filter fun i => v s i ≠ 0).card ≤ k) ∧
      X = ∑ s, Matrix.vecMulVec (v s) (v s)}

/-- The factor width `fw X`: the least `k` with `X ∈ FW_k`, as an element of `ℕ∞`. It is `⊤`
when there is no such `k` (for a matrix that is not positive semidefinite), and `fw 0 = 0`. -/
noncomputable def fw {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : X ∈ FW n k), (k : ℕ∞)

/-! ## Diagonal-orthogonal covariant maps

A real DOC triple of order `d` is three real `d × d` matrices `A` (the population matrix) and
`B`, `C` (the coherence matrices). Its DOC map `docMap T` acts on complex `d × d` matrices and
sends `E_ii` to `diag(A[:, i])` and, for `i ≠ j`, `E_ij` to `B_ij E_ij + C_ji E_ji`. -/

/-- Three real `d × d` matrices: the population matrix `A` and the coherence matrices `B` and
`C`. -/
structure DOCTriple (d : ℕ) where
  /-- The population matrix. -/
  A : Matrix (Fin d) (Fin d) ℝ
  /-- The first coherence matrix. -/
  B : Matrix (Fin d) (Fin d) ℝ
  /-- The second coherence matrix. -/
  C : Matrix (Fin d) (Fin d) ℝ

/-- The real symmetric coherence convention: `B` and `C` are symmetric, and `A`, `B`, `C` have
the same diagonal. -/
def DOCTriple.IsRealDOC {d : ℕ} (T : DOCTriple d) : Prop :=
  T.B.IsSymm ∧ T.C.IsSymm ∧ ∀ i, T.B i i = T.A i i ∧ T.C i i = T.A i i

/-- The DOC map of a triple, on complex `d × d` matrices: the diagonal of the image is `A`
applied to the diagonal of `Y`, and the entry `(i, j)` with `i ≠ j` is
`B_ij Y_ij + C_ij Y_ji`. So `E_ii ↦ diag(A[:, i])` and `E_ij ↦ B_ij E_ij + C_ji E_ji` for
`i ≠ j`. -/
noncomputable def docMap {d : ℕ} (T : DOCTriple d) (Y : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j =>
    if i = j then ∑ k, (T.A i k : ℂ) * Y k k else (T.B i j : ℂ) * Y i j + (T.C i j : ℂ) * Y j i

/-- The triple of the composition `docMap T ∘ docMap S` (`S` is applied first). Its population
is `T.A * S.A`; its coherence matrices have the diagonal of `T.A * S.A`, and off the diagonal
the entries `T.B_ij S.B_ij + T.C_ij S.C_ji` and `T.B_ij S.C_ij + T.C_ij S.B_ji`. For triples
`(A, B, B)` and `(D, E, E)` with `B`, `E` symmetric both are `2 B_ij E_ij`. -/
def DOCTriple.comp {d : ℕ} (T S : DOCTriple d) : DOCTriple d where
  A := T.A * S.A
  B := Matrix.of fun i j =>
    if i = j then (T.A * S.A) i i else T.B i j * S.B i j + T.C i j * S.C j i
  C := Matrix.of fun i j =>
    if i = j then (T.A * S.A) i i else T.B i j * S.C i j + T.C i j * S.B j i

/-! ## Choi matrices, channels, PPT and entanglement breaking

Maps are functions on complex `d × d` matrices. The Choi matrix is indexed by pairs `(i, k)`, the
first entry for the first tensor factor. -/

/-- The Choi matrix `∑_{i,j} E_ij ⊗ Φ(E_ij)`: its entry at `((i, k), (j, l))` is
`Φ(E_ij)_kl`. -/
noncomputable def choi {d : ℕ} (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q => Φ (Matrix.single p.1 q.1 1) p.2 q.2

/-- The partial transpose on the second tensor factor: the entry at `((i, k), (j, l))` is the
entry of `J` at `((i, l), (j, k))`. -/
def partialTranspose {d : ℕ} (J : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q => J (p.1, q.2) (q.1, p.2)

/-- PPT: the Choi matrix and its partial transpose are positive semidefinite. Unlike
`IsStrictPPT` it allows singular matrices, and unlike `IsChannel` it does not ask for preservation
of the trace. -/
def IsPPT {d : ℕ} (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (choi Φ).PosSemidef ∧ (partialTranspose (choi Φ)).PosSemidef

/-- Strictly PPT: the Choi matrix and its partial transpose are positive definite. -/
def IsStrictPPT {d : ℕ} (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (choi Φ).PosDef ∧ (partialTranspose (choi Φ)).PosDef

/-- A quantum channel, for a linear map `Φ` such as `docMap T`: the Choi matrix is positive
semidefinite, which for a linear map means that `Φ` is completely positive, and `Φ` preserves the
trace. The predicate does not itself ask for linearity. -/
def IsChannel {d : ℕ} (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (choi Φ).PosSemidef ∧ ∀ Y, (Φ Y).trace = Y.trace

/-- Entanglement breaking: the Choi matrix is separable, a finite sum of matrices `w w*` with
`w = u ⊗ v` a product vector, `w (i, k) = u_i v_k`. -/
def IsEntanglementBreaking {d : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ (r : ℕ) (u v : Fin r → Fin d → ℂ),
    choi Φ = ∑ s, Matrix.vecMulVec (fun p : Fin d × Fin d => u s p.1 * v s p.2)
      (star fun p : Fin d × Fin d => u s p.1 * v s p.2)

/-! ## TCP width

For `x, y ∈ ℂ^d` the atom `a(x, y)` is the triple `(|x|²(|y|²)ᵀ, z z*, w w*)` with
`z_i = x_i y_i` and `w_i = x_i conj(y_i)`; its width is the number of `i` with `x_i ≠ 0` or
`y_i ≠ 0`. -/

/-- `T ∈ TCP^k`: the triple is a finite sum of atoms `a(x_s, y_s)` of width at most `k`. The
population entry `(i, j)` is `∑ |x_{s,i}|² |y_{s,j}|²`, and the two coherence entries are
`∑ z_{s,i} conj(z_{s,j})` and `∑ w_{s,i} conj(w_{s,j})`. -/
def InTCP {d : ℕ} (k : ℕ) (T : DOCTriple d) : Prop :=
  ∃ (r : ℕ) (x y : Fin r → Fin d → ℂ),
    (∀ s, (Finset.univ.filter fun i => x s i ≠ 0 ∨ y s i ≠ 0).card ≤ k) ∧
    (∀ i j, T.A i j = ∑ s, ‖x s i‖ ^ 2 * ‖y s j‖ ^ 2) ∧
    (∀ i j, (T.B i j : ℂ) = ∑ s, x s i * y s i * star (x s j * y s j)) ∧
    (∀ i j, (T.C i j : ℂ) = ∑ s, x s i * star (y s i) * star (x s j * star (y s j)))

/-- The TCP width: the least `k` with `T ∈ TCP^k`, as an element of `ℕ∞`; it is `⊤` when the
triple is not a finite sum of atoms. The empty sum has width zero, as does the single atom
`a(0, 0)`. -/
noncomputable def tcpWidth {d : ℕ} (T : DOCTriple d) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : InTCP k T), (k : ℕ∞)

/-- The set of the TCP widths of the entanglement-breaking compositions of two PPT real DOC maps
of order `d`: the numbers `tcpWidth (T₁.comp T₂)` for real DOC triples `T₁`, `T₂` of order `d` in
the symmetric convention whose maps are PPT and for which `docMap T₁ ∘ docMap T₂` is entanglement
breaking. The maps need not preserve the trace. The number `W(d)` of the written statement is the
largest element of this set. -/
def compWidths (d : ℕ) : Set ℕ∞ :=
  {w | ∃ T₁ T₂ : DOCTriple d, T₁.IsRealDOC ∧ T₂.IsRealDOC ∧
    IsPPT (docMap T₁) ∧ IsPPT (docMap T₂) ∧
    IsEntanglementBreaking (docMap T₁ ∘ docMap T₂) ∧ tcpWidth (T₁.comp T₂) = w}

/-! ## Bit strings of inputs -/

/-- Self-delimiting binary code of a natural number: the length of its binary expansion in
unary, a `false`, and the binary digits. -/
def natCode (n : ℕ) : List Bool :=
  List.replicate n.bits.length true ++ false :: n.bits

/-- Code of a rational number in lowest terms: the sign of the numerator, the absolute value of
the numerator and the denominator. -/
def ratCode (q : ℚ) : List Bool :=
  decide (q.num < 0) :: (natCode q.num.natAbs ++ natCode q.den)

/-- Code of a square rational matrix: its entries row by row. -/
def matCode {n : ℕ} (X : Matrix (Fin n) (Fin n) ℚ) : List Bool :=
  (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j => ratCode (X i j)

/-- An input of the factor-width problem: a rational `n × n` matrix `X` and a number `k`. -/
structure FWInstance where
  /-- The order of the matrix. -/
  n : ℕ
  /-- The matrix. -/
  X : Matrix (Fin n) (Fin n) ℚ
  /-- The width bound. -/
  k : ℕ

/-- The bit string of an input of the factor-width problem: `n`, the entries of `X` and `k`. -/
def encFW (I : FWInstance) : List Bool := natCode I.n ++ matCode I.X ++ natCode I.k

/-- An input of the TCP-width problem: two triples of rational `d × d` matrices and a number
`k`. -/
structure DOCPairInstance where
  /-- The order of the matrices. -/
  d : ℕ
  /-- Population matrix of the first triple. -/
  A₁ : Matrix (Fin d) (Fin d) ℚ
  /-- First coherence matrix of the first triple. -/
  B₁ : Matrix (Fin d) (Fin d) ℚ
  /-- Second coherence matrix of the first triple. -/
  C₁ : Matrix (Fin d) (Fin d) ℚ
  /-- Population matrix of the second triple. -/
  A₂ : Matrix (Fin d) (Fin d) ℚ
  /-- First coherence matrix of the second triple. -/
  B₂ : Matrix (Fin d) (Fin d) ℚ
  /-- Second coherence matrix of the second triple. -/
  C₂ : Matrix (Fin d) (Fin d) ℚ
  /-- The width bound. -/
  k : ℕ

/-- The first triple of an input, as real matrices. -/
def DOCPairInstance.first (I : DOCPairInstance) : DOCTriple I.d :=
  ⟨I.A₁.map (↑), I.B₁.map (↑), I.C₁.map (↑)⟩

/-- The second triple of an input, as real matrices. -/
def DOCPairInstance.second (I : DOCPairInstance) : DOCTriple I.d :=
  ⟨I.A₂.map (↑), I.B₂.map (↑), I.C₂.map (↑)⟩

/-- The bit string of an input of the TCP-width problem: `d`, the six matrices and `k`. -/
def encDOCPair (I : DOCPairInstance) : List Bool :=
  natCode I.d ++ matCode I.A₁ ++ matCode I.B₁ ++ matCode I.C₁ ++ matCode I.A₂ ++ matCode I.B₂ ++
    matCode I.C₂ ++ natCode I.k

/-- The promise of the TCP-width problem for the constant `m`: both triples are real DOC triples
in the symmetric convention whose maps `Φ₁ = docMap first` and `Φ₂ = docMap second` are strictly
PPT quantum channels, `Φ₁ ∘ Φ₂` is entanglement breaking, both coherence matrices of the
composite triple have factor width at most `m`, and `m ≤ k`. -/
def DOCPairInstance.Promise (m : ℕ) (I : DOCPairInstance) : Prop :=
  I.first.IsRealDOC ∧ I.second.IsRealDOC ∧ IsChannel (docMap I.first) ∧
    IsChannel (docMap I.second) ∧ IsStrictPPT (docMap I.first) ∧
    IsStrictPPT (docMap I.second) ∧ IsEntanglementBreaking (docMap I.first ∘ docMap I.second) ∧
    fw (I.first.comp I.second).B ≤ m ∧ fw (I.first.comp I.second).C ≤ m ∧ m ≤ I.k

/-! ## NP-hardness of promise problems

"Polynomial time" is `Turing.TM2ComputableInPolyTime` of Mathlib: a Turing machine with finitely
many stacks computes the function on bit strings in a number of steps bounded by a polynomial in
the length of the input. -/

/-- The bit string of a pair of bit strings: every bit of the first one is preceded by a one, a
zero ends it, and the second one follows. -/
def pairCode (x c : List Bool) : List Bool := (x.flatMap fun b => [true, b]) ++ false :: c

/-- `P` is in NP: a polynomial-time machine checks certificates of polynomial length. -/
def InNP {α : Type} (enc : α → List Bool) (P : α → Prop) : Prop :=
  ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
    Nonempty (Turing.TM2ComputableInPolyTime
      (fun a : α × List Bool => pairCode (enc a.1) a.2) Computability.encodeBool V) ∧
    ∀ a, P a ↔ ∃ c : List Bool, c.length ≤ p.eval (enc a).length ∧ V (a, c) = true

/-- Distinguishing `Yes` from `No` under the promise `Promise` is NP-hard under polynomial-time
many-one reductions: for every language `L` of bit strings in NP there is a polynomial-time map
`f` whose values all satisfy the promise, with `f x` in `Yes` when `x ∈ L` and in `No` when
`x ∉ L`. -/
def PromiseNPHard {α : Type} (enc : α → List Bool) (Yes No Promise : α → Prop) : Prop :=
  ∀ L : List Bool → Prop, InNP (fun x => x) L →
    ∃ f : List Bool → α,
      Nonempty (Turing.TM2ComputableInPolyTime (fun x : List Bool => x) enc f) ∧
      ∀ x, Promise (f x) ∧ (L x → Yes (f x)) ∧ (¬ L x → No (f x))

/-! ## One published result -/

/-- A formula in conjunctive normal form with exactly three literals in each clause, on the
variables `0, …, vars - 1`. A literal is a variable with a sign: `(v, true)` is `v` and
`(v, false)` is its negation. A clause may repeat a variable. -/
structure E3CNF where
  /-- The number of variables. -/
  vars : ℕ
  /-- The clauses, each with three literals. -/
  clauses : List (Fin 3 → Fin vars × Bool)

/-- Some assignment makes a literal true in every clause. -/
def E3CNF.Satisfiable (φ : E3CNF) : Prop :=
  ∃ σ : Fin φ.vars → Bool, ∀ c ∈ φ.clauses, ∃ r, σ (c r).1 = (c r).2

/-- The number of clauses that the assignment `σ` satisfies, counted with multiplicity. -/
def E3CNF.numSat (φ : E3CNF) (σ : Fin φ.vars → Bool) : ℕ :=
  φ.clauses.countP fun c => decide (∃ r, σ (c r).1 = (c r).2)

/-- The bit string of a formula: the number of variables, the number of clauses, and for every
literal of every clause the variable and the sign. -/
def encE3CNF (φ : E3CNF) : List Bool :=
  natCode φ.vars ++ natCode φ.clauses.length ++
    φ.clauses.flatMap fun c => (List.finRange 3).flatMap fun r => natCode (c r).1.val ++ [(c r).2]

/-- Theorem 6.5 of J. Håstad, *Some optimal inapproximability results* (J. ACM 48, 2001): for
every `0 < ε < 1/8` it is NP-hard to distinguish satisfiable formulas with three literals per clause from
formulas with at least one clause in which every assignment satisfies at most a fraction
`7/8 + ε` of the clauses. -/
def HastadE3SAT : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 8 → PromiseNPHard encE3CNF E3CNF.Satisfiable
    (fun φ => φ.clauses ≠ [] ∧ ∀ σ, (φ.numSat σ : ℝ) ≤ (7 / 8 + ε) * φ.clauses.length)
    (fun _ => True)

/-! ## Statements

In all statements `Φ₁ = docMap T₁` is applied last and `Φ₂ = docMap T₂` first, so the composite
map is `docMap T₁ ∘ docMap T₂`, whose triple is `T₁.comp T₂` (`docMap_comp`). -/

/-- **Composition.** The DOC map of `T.comp S` is `docMap T ∘ docMap S`. -/
theorem docMap_comp {d : ℕ} (T S : DOCTriple d) : docMap (T.comp S) = docMap T ∘ docMap S := by
  sorry

/-- **Theorem A (exact encoding).** There is an integer `m ≥ 3` such that for every `n ≥ 1` and every real
positive semidefinite `n × n` matrix `X` there are two real DOC triples `T₁`, `T₂` of order `2mn`
in the symmetric convention with the following properties: `docMap T₁` and `docMap T₂` are
quantum channels with positive definite Choi matrices and positive definite partially transposed
Choi matrices; `docMap T₁ ∘ docMap T₂` is entanglement breaking; the coherence matrices of `T₁`,
of `T₂` and of the composite triple `T₁.comp T₂` have factor width at most `m`; and the TCP
width `w` of `T₁.comp T₂` satisfies `fw X ≤ w ≤ max m (fw X)`, so that `w = fw X` when
`m ≤ fw X`. -/
theorem encoding : ∃ m : ℕ, 3 ≤ m ∧
    ∀ n : ℕ, 1 ≤ n → ∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef →
      ∃ T₁ T₂ : DOCTriple (2 * m * n), T₁.IsRealDOC ∧ T₂.IsRealDOC ∧
        IsChannel (docMap T₁) ∧ IsChannel (docMap T₂) ∧
        IsStrictPPT (docMap T₁) ∧ IsStrictPPT (docMap T₂) ∧
        IsEntanglementBreaking (docMap T₁ ∘ docMap T₂) ∧
        fw T₁.B ≤ m ∧ fw T₁.C ≤ m ∧ fw T₂.B ≤ m ∧ fw T₂.C ≤ m ∧
        fw (T₁.comp T₂).B ≤ m ∧ fw (T₁.comp T₂).C ≤ m ∧
        fw X ≤ tcpWidth (T₁.comp T₂) ∧ tcpWidth (T₁.comp T₂) ≤ max (m : ℕ∞) (fw X) ∧
        ((m : ℕ∞) ≤ fw X → tcpWidth (T₁.comp T₂) = fw X) := by
  sorry

/-- **Linear growth.** There is an integer `m ≥ 3` with three properties.
1. The encoding of `encoding` holds with this `m`.
2. For every `k ≥ m` there are two real DOC triples of order `2mk` whose maps are strictly PPT
   quantum channels, whose composition is entanglement breaking and has TCP width exactly `k`, and
   whose composite coherence matrices have factor width at most `m`.
3. For every order `d` there is a largest TCP width `w` of an entanglement-breaking composition of
   two PPT real DOC maps of order `d` (the largest element of `compWidths d`). It satisfies
   `w ≤ d`, and `⌊d / (2m)⌋ ≤ w` if `d ≥ 2m²`. The division `d / (2 * m)` is that of natural
   numbers, which rounds down. -/
theorem linear_growth : ∃ m : ℕ, 3 ≤ m ∧
    (∀ n : ℕ, 1 ≤ n → ∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef →
      ∃ T₁ T₂ : DOCTriple (2 * m * n), T₁.IsRealDOC ∧ T₂.IsRealDOC ∧
        IsChannel (docMap T₁) ∧ IsChannel (docMap T₂) ∧
        IsStrictPPT (docMap T₁) ∧ IsStrictPPT (docMap T₂) ∧
        IsEntanglementBreaking (docMap T₁ ∘ docMap T₂) ∧
        fw T₁.B ≤ m ∧ fw T₁.C ≤ m ∧ fw T₂.B ≤ m ∧ fw T₂.C ≤ m ∧
        fw (T₁.comp T₂).B ≤ m ∧ fw (T₁.comp T₂).C ≤ m ∧
        fw X ≤ tcpWidth (T₁.comp T₂) ∧ tcpWidth (T₁.comp T₂) ≤ max (m : ℕ∞) (fw X) ∧
        ((m : ℕ∞) ≤ fw X → tcpWidth (T₁.comp T₂) = fw X)) ∧
    (∀ k : ℕ, m ≤ k → ∃ T₁ T₂ : DOCTriple (2 * m * k), T₁.IsRealDOC ∧ T₂.IsRealDOC ∧
      IsChannel (docMap T₁) ∧ IsChannel (docMap T₂) ∧
      IsStrictPPT (docMap T₁) ∧ IsStrictPPT (docMap T₂) ∧
      IsEntanglementBreaking (docMap T₁ ∘ docMap T₂) ∧
      fw (T₁.comp T₂).B ≤ m ∧ fw (T₁.comp T₂).C ≤ m ∧ tcpWidth (T₁.comp T₂) = k) ∧
    ∀ d : ℕ, ∃ w : ℕ, IsGreatest (compWidths d) (w : ℕ∞) ∧ w ≤ d ∧
      (2 * m ^ 2 ≤ d → d / (2 * m) ≤ w) := by
  sorry

/-- **Theorem B (factor width).** Assume Håstad's theorem (`HastadE3SAT`). Given a rational
matrix `X` and a number `k`, it is NP-hard under polynomial-time many-one reductions to
distinguish `fw X ≤ k` from `fw X > (1 + 1/256) k`, under the promise that `X` is positive
semidefinite. -/
theorem fw_gap_np_hard (hH : HastadE3SAT) :
    PromiseNPHard encFW (fun I => fw (I.X.map ((↑) : ℚ → ℝ)) ≤ I.k)
      (fun I => (1 + 1 / 256 : ℝ≥0∞) * I.k < fw (I.X.map ((↑) : ℚ → ℝ)))
      (fun I => (I.X.map ((↑) : ℚ → ℝ)).PosSemidef) := by
  sorry

/-- **Theorem B with a lower bound on `k`.** Assume Håstad's theorem (`HastadE3SAT`). For every
number `kmin`, the problem of `fw_gap_np_hard` stays NP-hard under the promise that `X` is
positive semidefinite and `kmin ≤ k`. -/
theorem fw_gap_np_hard_ge (hH : HastadE3SAT) (kmin : ℕ) :
    PromiseNPHard encFW (fun I => fw (I.X.map ((↑) : ℚ → ℝ)) ≤ I.k)
      (fun I => (1 + 1 / 256 : ℝ≥0∞) * I.k < fw (I.X.map ((↑) : ℚ → ℝ)))
      (fun I => (I.X.map ((↑) : ℚ → ℝ)).PosSemidef ∧ kmin ≤ I.k) := by
  sorry

/-- **The whole result.** Assume Håstad's theorem (`HastadE3SAT`). There is an integer `m ≥ 3` with three
properties.
1. The encoding of `encoding` with this `m`: for every `n ≥ 1` and every real positive
   semidefinite `n × n` matrix `X`, two real DOC triples of order `2mn` whose maps are strictly
   PPT quantum channels, with entanglement-breaking composition, coherence matrices (of both
   triples and of the composite triple) of factor width at most `m`, and composite TCP width `w`
   with `fw X ≤ w ≤ max m (fw X)`.
2. Distinguishing `fw X ≤ k` from `fw X > (1 + 1/256) k` for rational positive semidefinite `X`
   is NP-hard under polynomial-time many-one reductions.
3. Given two triples of rational matrices and a number `k`, distinguishing TCP width at most `k`
   from TCP width greater than `(1 + 1/256) k` for the composite triple is NP-hard under
   polynomial-time many-one reductions, under the promise `DOCPairInstance.Promise m`: both
   triples are real DOC triples whose maps are strictly PPT quantum channels, their composition is
   entanglement breaking, both composite coherence matrices have factor width at most `m`, and
   `m ≤ k`. -/
theorem doc_fw_encoding_gap_np_hard (hH : HastadE3SAT) :
    ∃ m : ℕ, 3 ≤ m ∧
      (∀ n : ℕ, 1 ≤ n → ∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef →
        ∃ T₁ T₂ : DOCTriple (2 * m * n), T₁.IsRealDOC ∧ T₂.IsRealDOC ∧
          IsChannel (docMap T₁) ∧ IsChannel (docMap T₂) ∧
          IsStrictPPT (docMap T₁) ∧ IsStrictPPT (docMap T₂) ∧
          IsEntanglementBreaking (docMap T₁ ∘ docMap T₂) ∧
          fw T₁.B ≤ m ∧ fw T₁.C ≤ m ∧ fw T₂.B ≤ m ∧ fw T₂.C ≤ m ∧
          fw (T₁.comp T₂).B ≤ m ∧ fw (T₁.comp T₂).C ≤ m ∧
          fw X ≤ tcpWidth (T₁.comp T₂) ∧ tcpWidth (T₁.comp T₂) ≤ max (m : ℕ∞) (fw X)) ∧
      PromiseNPHard encFW (fun I => fw (I.X.map ((↑) : ℚ → ℝ)) ≤ I.k)
        (fun I => (1 + 1 / 256 : ℝ≥0∞) * I.k < fw (I.X.map ((↑) : ℚ → ℝ)))
        (fun I => (I.X.map ((↑) : ℚ → ℝ)).PosSemidef) ∧
      PromiseNPHard encDOCPair (fun I => tcpWidth (I.first.comp I.second) ≤ I.k)
        (fun I => (1 + 1 / 256 : ℝ≥0∞) * I.k < tcpWidth (I.first.comp I.second))
        (DOCPairInstance.Promise m) := by
  sorry

end FactorWidthTwoPptChannelCompositions
end
