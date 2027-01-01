/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Defs
public import FactorWidthTwoPptChannelCompositions.Arith

/-! # Reading and writing numbers in polynomial time

Parsers for the codes `natCode` and `ratCode` of `Defs`, and the fact that writing these codes
takes polynomial time. -/
@[expose] public section
noncomputable section
open Function
namespace FactorWidthTwoPptChannelCompositions

/-! ## Parsers

A parser `p : List Bool → α × List Bool` returns a value and the rest of the input. -/

/-- The parser reads every value of the code and leaves the rest. -/
def Reads {α : Type} (p : List Bool → α × List Bool) (c : α → List Bool) : Prop :=
  ∀ a r, p (c a ++ r) = (a, r)

/-- The rest is no longer than the input. -/
def Shrinks {α : Type} (p : List Bool → α × List Bool) : Prop := ∀ w, size (p w).2 ≤ size w

/-- One parser after another. -/
def pairP {α β : Type} (p : List Bool → α × List Bool) (q : List Bool → β × List Bool) :
    List Bool → (α × β) × List Bool := fun w =>
  (((p w).1, (q (p w).2).1), (q (p w).2).2)

/-- One code after another. -/
def seqCode {α β : Type} (c : α → List Bool) (d : β → List Bool) (a : α × β) : List Bool :=
  c a.1 ++ d a.2

theorem Reads.pair {α β : Type} {p : List Bool → α × List Bool} {q : List Bool → β × List Bool}
    {c : α → List Bool} {d : β → List Bool} (hp : Reads p c) (hq : Reads q d) :
    Reads (pairP p q) (seqCode c d) :=
  fun a r => by simp only [pairP, seqCode, List.append_assoc, hp a.1, hq a.2]

theorem Shrinks.pair {α β : Type} {p : List Bool → α × List Bool} {q : List Bool → β × List Bool}
    (hp : Shrinks p) (hq : Shrinks q) : Shrinks (pairP p q) :=
  fun w => (hq _).trans (hp w)

theorem polyTime_pairP {α β : Type} [Enc α] [Enc β] {p : List Bool → α × List Bool}
    {q : List Bool → β × List Bool} (hp : PolyTime p) (hq : PolyTime q) : PolyTime (pairP p q) := by
  unfold pairP; with_reducible_and_instances fun_prop

/-- Number of leading `true` symbols. -/
def lead (w : List Bool) : ℕ := w.foldr (fun b n => if b = true then n + 1 else 0) 0

@[fun_prop]
theorem polyTime_lead : PolyTime lead :=
  PolyTime.foldr (l := fun w : List Bool => w) (i := fun _ => 0)
    (g := fun _ b n => if b = true then n + 1 else 0) (by with_reducible_and_instances fun_prop)
        (by with_reducible_and_instances fun_prop)
    (by with_reducible_and_instances fun_prop) 13 fun a x s => by
      have h := size_add_le s 1
      have h1 : size (1 : ℕ) = 7 := by rw [size_nat]; simp
      have h0 : size (0 : ℕ) = 1 := by rw [size_nat]; simp
      simp only [Polynomial.eval_ofNat]
      split_ifs <;> omega

theorem lead_replicate (k : ℕ) (r : List Bool) :
    lead (List.replicate k true ++ false :: r) = k := by
  induction k with
  | zero => simp [lead]
  | succ k ih => simpa [lead, List.replicate_succ] using ih

/-- Reads `natCode`. -/
def natP : List Bool → ℕ × List Bool := fun w =>
  (ofBits ((w.drop (lead w + 1)).take (lead w)), (w.drop (lead w + 1)).drop (lead w))

theorem reads_natP : Reads natP natCode := fun n r => by
  have h : natCode n ++ r = List.replicate n.bits.length true ++ false :: (n.bits ++ r) := by
    simp [natCode]
  have h' : (List.replicate n.bits.length true ++ false :: (n.bits ++ r)).drop
      (n.bits.length + 1) = n.bits ++ r := by
    rw [← List.drop_drop, List.drop_left' (by simp)]; rfl
  rw [h, natP, lead_replicate, h', List.take_left' rfl, List.drop_left' rfl, ofBits_bits]

theorem shrinks_natP : Shrinks natP := fun _ => (size_drop_le _ _).trans (size_drop_le _ _)

@[fun_prop]
theorem polyTime_natP : PolyTime natP := by unfold natP; with_reducible_and_instances fun_prop

/-- Reads `ratCode`. -/
def ratP : List Bool → ℚ × List Bool := fun w =>
  (mkRat (if w.headD false = true then -((pairP natP natP w.tail).1.1 : ℤ)
    else (pairP natP natP w.tail).1.1) (pairP natP natP w.tail).1.2, (pairP natP natP w.tail).2)

theorem reads_ratP : Reads ratP ratCode := fun x r => by
  have h : (ratCode x ++ r).tail = seqCode natCode natCode (x.num.natAbs, x.den) ++ r := by
    simp [ratCode, seqCode]
  have h' : (ratCode x ++ r).headD false = decide (x.num < 0) := by simp [ratCode]
  rw [ratP, h, h', reads_natP.pair reads_natP]
  simp only [decide_eq_true_eq]
  rw [show (if x.num < 0 then -(x.num.natAbs : ℤ) else x.num.natAbs) = x.num by
    split_ifs <;> omega, Rat.mkRat_self]

theorem shrinks_ratP : Shrinks ratP := fun _ =>
  (shrinks_natP.pair shrinks_natP _).trans (size_tail_le _)

@[fun_prop]
theorem polyTime_ratP : PolyTime ratP := by
  have h := polyTime_pairP polyTime_natP polyTime_natP
  unfold ratP; with_reducible_and_instances fun_prop

namespace PolyTime
variable {α : Type} [Enc α]

@[fun_prop]
theorem natCode {f : α → ℕ} (hf : PolyTime f) :
    PolyTime fun a => FactorWidthTwoPptChannelCompositions.natCode (f a) := by
  have h := replicate (u := fun a => ⟨(f a).bits.length⟩)
      (by with_reducible_and_instances fun_prop) (const' true)
  exact ((h.append (const' [false])).append hf.bits).congr fun a => by
    simp [FactorWidthTwoPptChannelCompositions.natCode]

@[fun_prop]
theorem ratCode {f : α → ℚ} (hf : PolyTime f) :
    PolyTime fun a => FactorWidthTwoPptChannelCompositions.ratCode (f a) := by
  have h : PolyTime fun a => decide ((f a).num < 0) ::
      (FactorWidthTwoPptChannelCompositions.natCode (f a).num.natAbs ++
        FactorWidthTwoPptChannelCompositions.natCode (f a).den) := by
    with_reducible_and_instances fun_prop
  exact h

end PolyTime

end FactorWidthTwoPptChannelCompositions
end
end
