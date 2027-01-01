/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Gap.Defs
public import FactorWidthTwoPptChannelCompositions.Codec

/-! # Reading the literals of a formula from its bit string

A polynomial-time parser `parseLits` on bit strings with `parseLits (encE3CNF φ) = litList φ`:
it reads the number of variables and the number `M` of clauses, then `3 M` times a variable
(`natCode`) followed by its sign bit. The number of rounds is capped by the length of the input,
so that the parser runs in polynomial time on every bit string. -/
@[expose] public section
noncomputable section
open Function
namespace FactorWidthTwoPptChannelCompositions.Lits

/-- One round of the parser: from the state (rest of the input, literals read so far in reverse
order) read a variable with `natP` and the next bit as its sign (`false` if there is none), and
push the literal. -/
def litStep (s : List Bool × List (ℕ × Bool)) : List Bool × List (ℕ × Bool) :=
  ((natP s.1).2.tail, ((natP s.1).1, (natP s.1).2.headD false) :: s.2)

/-- The literal parser: read two numbers `vars` and `M` with `natP`, then run `litStep`
`min (3 M) w.length` times on the rest, and return the literals read, in order. -/
def parseLits (w : List Bool) : List (ℕ × Bool) :=
  (litStep^[min (3 * (natP (natP w).2).1) w.length] ((natP (natP w).2).2, [])).2.reverse

/-- The bit string of a list of literals: each variable as `natCode`, followed by its sign. -/
def litsCode (ls : List (ℕ × Bool)) : List Bool := ls.flatMap fun p => natCode p.1 ++ [p.2]

/-- Needed for `parseLits_encE3CNF`. -/
theorem iterate_litStep (ls : List (ℕ × Bool)) : ∀ (r : List Bool) (acc : List (ℕ × Bool)),
    litStep^[ls.length] (litsCode ls ++ r, acc) = (r, ls.reverse ++ acc) := by
  induction ls with
  | nil => intro r acc; simp [litsCode]
  | cons p ls ih =>
    intro r acc
    have h : litStep (litsCode (p :: ls) ++ r, acc) = (litsCode ls ++ r, p :: acc) := by
      have e : litsCode (p :: ls) ++ r = natCode p.1 ++ (p.2 :: (litsCode ls ++ r)) := by
        simp [litsCode]
      rw [litStep, e, reads_natP]
      rfl
    rw [List.length_cons, iterate_succ_apply, h, ih]
    simp

/-- Needed for `parseLits_encE3CNF`. -/
theorem length_litsCode (ls : List (ℕ × Bool)) : ls.length ≤ (litsCode ls).length := by
  induction ls with
  | nil => simp [litsCode]
  | cons p ls ih =>
    have : (litsCode (p :: ls)).length = (natCode p.1).length + 1 + (litsCode ls).length := by
      simp [litsCode]; omega
    rw [this, List.length_cons]; omega

/-- Needed for `parseLits_encE3CNF`. -/
theorem length_litList' (φ : E3CNF) : (litList φ).length = 3 * φ.clauses.length := by
  simp [litList, List.length_flatMap, mul_comm]

/-- Needed for `parseLits_encE3CNF`. -/
theorem encE3CNF_eq (φ : E3CNF) :
    encE3CNF φ = natCode φ.vars ++ natCode φ.clauses.length ++ litsCode (litList φ) := by
  simp [encE3CNF, litsCode, litList, List.flatMap_assoc, List.finRange_succ]

/-- Needed for `promiseNPHard_of_lits` (Section 4.1 of the written proof, the passage from
formulas to literal lists). -/
theorem parseLits_encE3CNF (φ : E3CNF) : parseLits (encE3CNF φ) = litList φ := by
  have hlen := length_litList' φ
  have e : encE3CNF φ = natCode φ.vars ++ (natCode φ.clauses.length ++
      (litsCode (litList φ) ++ [])) := by
    rw [encE3CNF_eq]; simp
  have hmin : min (3 * φ.clauses.length) (encE3CNF φ).length = (litList φ).length := by
    have := length_litsCode (litList φ)
    rw [encE3CNF_eq]; simp only [List.length_append]; omega
  have h2 : natP (natP (encE3CNF φ)).2 = (φ.clauses.length, litsCode (litList φ) ++ []) := by
    rw [e, reads_natP, reads_natP]
  unfold parseLits
  rw [h2]
  dsimp only
  rw [hmin, iterate_litStep]
  simp

/-- Needed for `polyTime_parseLits`. -/
theorem polyTime_litStep : PolyTime litStep := by
  unfold litStep; with_reducible_and_instances fun_prop

/-- Needed for `promiseNPHard_of_lits` (Section 4.1 of the written proof). -/
theorem polyTime_parseLits : PolyTime parseLits := by
  obtain ⟨qn, hqn⟩ := polyTime_natP.size_le
  have hu : PolyTime fun w : List Bool => Unary.mk (min (3 * (natP (natP w).2).1) w.length) := by
    with_reducible_and_instances fun_prop
  have hi : PolyTime fun w : List Bool => ((natP (natP w).2).2, ([] : List (ℕ × Bool))) := by
    with_reducible_and_instances fun_prop
  have hg : PolyTime fun p : List Bool × (List Bool × List (ℕ × Bool)) => litStep p.2 :=
    polyTime_litStep.comp' PolyTime.id'.snd
  have h := PolyTime.iterate_inv (g := fun _ => litStep) hg hu hi
    (fun w s => size s.1 ≤ size w)
    (fun w => (shrinks_natP _).trans (shrinks_natP w)) (qn + 7) fun w s hs => by
      have h1 := shrinks_natP s.1
      have h2 := size_tail_le (natP s.1).2
      have h3 : size (natP s.1).1 ≤ qn.eval (size w) := by
        have := hqn s.1
        have := eval_le (p := qn) hs
        rw [size_prod] at *
        omega
      refine ⟨h2.trans (h1.trans hs), ?_⟩
      simp only [litStep, size_prod, size_cons, size_bool, Polynomial.eval_add,
        Polynomial.eval_ofNat]
      have := size_prod s
      omega
  exact h.snd.reverse

end FactorWidthTwoPptChannelCompositions.Lits
end
end
