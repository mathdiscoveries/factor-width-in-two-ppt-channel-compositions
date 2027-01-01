/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Gap.Main
public import FactorWidthTwoPptChannelCompositions.Codec
public import FactorWidthTwoPptChannelCompositions.Simulate
public import FactorWidthTwoPptChannelCompositions.Lits.Parse
public import FactorWidthTwoPptChannelCompositions.Lits.Entry

/-! # Reductions from formulas given by their literals

Håstad's theorem (`HastadE3SAT`, with `ε = 1/16`) gives, for every language in NP, a
polynomial-time map to formulas. Reading the literals of a formula from its bit string takes
polynomial time, so a polynomial-time map on literal lists that sends satisfiable lists into a
set `Yes` and lists of the second kind (`LitNo`) into a set `No`, both inside a promise, gives
NP-hardness of the promise problem. Also: the entries of `Y_φ`, the copies and the code of a
matrix given by its entries are computed in polynomial time. -/
@[expose] public section
noncomputable section
namespace FactorWidthTwoPptChannelCompositions

/-- NP-hardness from a map on literal lists (Section 4.1 of the written proof). -/
theorem promiseNPHard_of_lits (hH : HastadE3SAT) {α : Type} (enc : α → List Bool)
    (Yes No Pr : α → Prop) (F : List (ℕ × Bool) → α) (hF : PolyTime fun L => enc (F L))
    (hyes : ∀ L : List (ℕ × Bool), L.length % 3 = 0 → LitSatisfiable L → Pr (F L) ∧ Yes (F L))
    (hno : ∀ L : List (ℕ × Bool), L.length % 3 = 0 → LitNo L → Pr (F L) ∧ No (F L)) :
    PromiseNPHard enc Yes No Pr := by
  intro L hL
  obtain ⟨g, ⟨M⟩, hg⟩ := hH (1 / 16) (by norm_num) (by norm_num) L hL
  have hP : PolyTime fun x : List Bool => encE3CNF (g x) := polyTime_of_computable M
  have hc : PolyTime fun x : List Bool => enc (F (Lits.parseLits (encE3CNF (g x)))) :=
    hF.comp' (Lits.polyTime_parseLits.comp' hP)
  refine ⟨fun x => F (litList (g x)),
    PolyTime.computable (ea := fun x => x) (g := fun x => F (litList (g x)))
      (fun x => enc (F (Lits.parseLits (encE3CNF (g x))))) (hc.comp' PolyTime.val')
      (fun x => by simp only [Lits.parseLits_encE3CNF]), fun x => ?_⟩
  have h3 : (litList (g x)).length % 3 = 0 := by rw [length_litList]; omega
  by_cases hx : L x
  · have h := hyes _ h3 (litSatisfiable_of_satisfiable _ ((hg x).2.1 hx))
    exact ⟨h.1, fun _ => h.2, fun h' => absurd hx h'⟩
  · have hn := (hg x).2.2 hx
    have h := hno _ h3 (litNo_of_no _ hn.1 hn.2)
    exact ⟨h.1, fun h' => absurd h' hx, fun _ => h.2⟩

theorem polyTime_yEntry : PolyTime fun p : List (ℕ × Bool) × ℕ × ℕ => yEntry p.1 p.2.1 p.2.2 := by
  exact Lits.polyTime_yEntryAux

theorem polyTime_litCopies (r : ℕ) :
    PolyTime fun p : List (ℕ × Bool) × ℕ => litCopies p.1 p.2 r := by
  unfold litCopies
  with_reducible_and_instances fun_prop

theorem matCode_eq (n : ℕ) (F : ℕ → ℕ → ℚ) :
    matCode (Matrix.of fun i j : Fin n => F i j) =
      (List.range n).flatMap fun i => (List.range n).flatMap fun j => ratCode (F i j) := by
  have h : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i h1 h2 => by simp
  rw [matCode, ← h, List.flatMap_map]
  refine congrArg (List.flatMap · _) (funext fun i => ?_)
  rw [List.flatMap_map]
  rfl

theorem polyTime_matCode {α : Type} [Enc α] {n : α → ℕ} {F : α → ℕ → ℕ → ℚ}
    (hn : PolyTime fun a => Unary.mk (n a)) (hF : PolyTime fun p : α × ℕ × ℕ => F p.1 p.2.1 p.2.2) :
    PolyTime fun a => matCode (Matrix.of fun i j : Fin (n a) => F a i j) := by
  have hn' : PolyTime fun p : α × ℕ => Unary.mk (n p.1) :=
    hn.comp' (f := fun p : α × ℕ => p.1) PolyTime.id'.fst
  have hr : PolyTime fun p : α × ℕ => List.range (n p.1) :=
    (PolyTime.range hn').congr fun _ => rfl
  have hr0 : PolyTime fun a : α => List.range (n a) :=
    (PolyTime.range hn).congr fun _ => rfl
  have hF' : PolyTime fun p : (α × ℕ) × ℕ => ratCode (F p.1.1 p.1.2 p.2) :=
    PolyTime.ratCode (hF.comp' (f := fun p : (α × ℕ) × ℕ => (p.1.1, p.1.2, p.2)) (by fun_prop))
  have h1 : PolyTime fun p : α × ℕ =>
      (List.range (n p.1)).flatMap fun j => ratCode (F p.1 p.2 j) :=
    PolyTime.flatMap (α := α × ℕ) (β := ℕ) (γ := Bool) (f := fun p j => ratCode (F p.1 p.2 j))
      (l := fun p => List.range (n p.1)) hr hF'
  have h2 : PolyTime fun a => (List.range (n a)).flatMap fun i =>
      (List.range (n a)).flatMap fun j => ratCode (F a i j) :=
    PolyTime.flatMap (α := α) (β := ℕ) (γ := Bool)
      (f := fun a i => (List.range (n a)).flatMap fun j => ratCode (F a i j))
      (l := fun a => List.range (n a)) hr0 h1
  exact h2.congr fun a => matCode_eq _ _

end FactorWidthTwoPptChannelCompositions
