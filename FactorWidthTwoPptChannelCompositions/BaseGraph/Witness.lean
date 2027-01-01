/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.BaseGraph.Bfs

/-! # A locally positive witness

Lemma 2.2 of the written proof. For a graph `G` on a finite type, `witness G α R` is the matrix
`H u v = (-α)^(dist u v)` when `u` and `v` are connected with `dist u v ≤ R`, and `0` otherwise.

* `quad_witness_nonneg_of_ball`: for `0 ≤ α < 1`, the quadratic form of `H` is nonnegative on
  vectors supported on a set `C` of at most `s` vertices, all reachable from one vertex `r` within
  distance `ρ`, when every cycle is longer than `N ≥ 4ρ` and
  `(s - 1) α^(R+1) (2 + 2 α² s) ≤ 1 - α²`.
* `quad_witness_nonneg`: the same for every set of at most `s` vertices, reachable from one
  another or not, with the condition `4 (s - 1) R ≤ N` in place of `4ρ ≤ N` and the other
  conditions (`0 ≤ α < 1` among them) unchanged. The set splits into groups of vertices joined by
  chains of steps of length at most `R`; the form is the sum of the forms of the groups, and each
  group lies in a ball of radius `(s - 1) R` around any of its points.

This replaces the forest of shortest paths of the written proof by a breadth-first tree of `G`
around each group, and the constant `β(α, Δ)` of Lemma 2.1 by `(1 - α²) / (2 + 2 α² s)`, so that no
bound on the degrees is needed.
-/

@[expose] public section

namespace FactorWidthTwoPptChannelCompositions.BaseGraph

open SimpleGraph Finset

variable {V : Type*} (G : SimpleGraph V)

open Classical in
/-- The matrix `H` of Lemma 2.2 of the written proof: `H u v = (-α)^(dist u v)` if `u` and `v` are
connected in `G` and `dist u v ≤ R`, and `H u v = 0` otherwise. -/
noncomputable def witness (α : ℝ) (R : ℕ) (u v : V) : ℝ :=
  if G.Reachable u v ∧ G.dist u v ≤ R then (-α) ^ G.dist u v else 0

/-- Section 2.3 of the written proof (`H` is real symmetric). -/
lemma witness_symm (α : ℝ) (R : ℕ) (u v : V) : witness G α R v u = witness G α R u v := by
  unfold witness
  have e : G.dist v u = G.dist u v := dist_comm
  split_ifs with h1 h2 h2
  · rw [e]
  · exact absurd ⟨h1.1.symm, e ▸ h1.2⟩ h2
  · exact absurd ⟨h2.1.symm, e.symm ▸ h2.2⟩ h1
  · rfl

/-- First claim of Lemma 2.2 of the written proof. -/
lemma witness_self (α : ℝ) (R : ℕ) (v : V) : witness G α R v v = 1 := by
  simp [witness]

/-- The value of `H` on edges, used in (B3) of Section 2.3 of the written proof. -/
lemma witness_adj (α : ℝ) {R : ℕ} (hR : 1 ≤ R) {u v : V} (h : G.Adj u v) :
    witness G α R u v = -α := by
  simp [witness, dist_eq_one_iff_adj.mpr h, h.reachable, hR]

/-- Lemma 2.2 of the written proof for a set inside a ball (one group of vertices). -/
theorem quad_witness_nonneg_of_ball [Fintype V] [DecidableEq V] {α : ℝ} {R s N ρ : ℕ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hg : ∀ x (c : G.Walk x x), c.IsCycle → N < c.length)
    (hmargin : ((s : ℝ) - 1) * α ^ (R + 1) * (2 + 2 * α ^ 2 * s) ≤ 1 - α ^ 2)
    (hρ : 4 * ρ ≤ N) (r : V) (C : Finset V)
    (hC : ∀ v ∈ C, G.Reachable r v ∧ G.dist r v ≤ ρ) (hCs : C.card ≤ s) (c : V → ℝ)
    (hc : ∀ v ∉ C, c v = 0) :
    0 ≤ ∑ u, ∑ v, c u * witness G α R u v * c v := by
  set K := treeKernel α (bfsPar G r) (G.dist r) with hKdef
  have hpar : ∀ v, 0 < G.dist r v → G.dist r (bfsPar G r v) + 1 = G.dist r v :=
    fun v hv => (bfsPar_spec G hv).2
  have hα2 : α ^ 2 < 1 := by nlinarith
  have hlow := treeKernel_lower hpar hα2 c C hCs hc
  have hKuv : ∀ u ∈ C, ∀ v ∈ C, K u v = (-α) ^ G.dist u v := by
    intro u hu v hv
    have h1 := (hC u hu).2
    have h2 := (hC v hv).2
    exact treeKernel_bfs_eq G hg α (hC u hu).1 (hC v hv).1 (by omega)
  set ε := α ^ (R + 1) with hεdef
  have hε0 : 0 ≤ ε := by positivity
  -- each entry of `H - K` is bounded by `ε` off the diagonal and vanishes on it
  have hZ : ∀ u v, -(ε * (|c u| * |c v| * (1 - if u = v then 1 else 0))) ≤
      c u * (witness G α R u v - K u v) * c v := by
    intro u v
    by_cases hu : u ∈ C
    · by_cases hv : v ∈ C
      · rw [hKuv u hu v hv]
        have hreach : G.Reachable u v := (hC u hu).1.symm.trans (hC v hv).1
        by_cases hd : G.dist u v ≤ R
        · have : witness G α R u v = (-α) ^ G.dist u v := by simp [witness, hreach, hd]
          rw [this, sub_self, mul_zero, zero_mul, neg_nonpos]
          have : 0 ≤ (1 - if u = v then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          positivity
        · have hne : u ≠ v := by
            rintro rfl
            simp at hd
          have hw : witness G α R u v = 0 := by simp [witness, hd]
          simp only [hw, hne, ↓reduceIte, sub_zero, mul_one, zero_sub]
          have hab : |(-α) ^ G.dist u v| ≤ ε := by
            rw [abs_pow, abs_neg, abs_of_nonneg hα0]
            exact pow_le_pow_of_le_one hα0 hα1.le (by omega)
          have h1 := neg_abs_le (c u * -(-α) ^ G.dist u v * c v)
          rw [abs_mul, abs_mul, abs_neg] at h1
          have h2 : |c u| * |(-α) ^ G.dist u v| * |c v| ≤ |c u| * ε * |c v| := by
            gcongr
          nlinarith
      · rw [hc v hv]
        simp
    · rw [hc u hu]
      simp
  -- the off-diagonal sum
  have hoff : ∑ u, ∑ v, |c u| * |c v| * (1 - if u = v then (1 : ℝ) else 0) =
      (∑ u, |c u|) ^ 2 - ∑ u, c u ^ 2 := by
    simp only [mul_sub, mul_one, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq, mem_univ,
      ↓reduceIte, ← sum_mul_sum, sq]
    simp only [← sq, sq_abs]
  have hcs : (∑ u, |c u|) ^ 2 ≤ s * ∑ u, c u ^ 2 := by
    have e1 : ∑ u, |c u| = ∑ u ∈ C, |c u| :=
      (sum_subset (subset_univ C) fun v _ hv => by simp [hc v hv]).symm
    have e2 : ∑ u, c u ^ 2 = ∑ u ∈ C, c u ^ 2 :=
      (sum_subset (subset_univ C) fun v _ hv => by simp [hc v hv]).symm
    have h := sq_sum_le_card_mul_sum_sq (s := C) (f := fun u => |c u|)
    simp only [sq_abs] at h
    rw [e1, e2]
    have : (C.card : ℝ) ≤ s := by exact_mod_cast hCs
    calc (∑ u ∈ C, |c u|) ^ 2 ≤ C.card * ∑ u ∈ C, c u ^ 2 := h
      _ ≤ s * ∑ u ∈ C, c u ^ 2 :=
        mul_le_mul_of_nonneg_right this (sum_nonneg fun _ _ => sq_nonneg _)
  set T := ∑ u, c u ^ 2 with hT
  have hT0 : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  set QK := ∑ a, ∑ b, c a * K a b * c b with hQK
  have hsplit : ∑ u, ∑ v, c u * witness G α R u v * c v =
      QK + ∑ u, ∑ v, c u * (witness G α R u v - K u v) * c v := by
    rw [hQK, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    ring
  have hZsum : -(ε * ((s - 1) * T)) ≤ ∑ u, ∑ v, c u * (witness G α R u v - K u v) * c v := by
    have h := sum_le_sum fun u (_ : u ∈ univ) => sum_le_sum fun v (_ : v ∈ univ) => hZ u v
    simp only [sum_neg_distrib, ← mul_sum] at h
    rw [hoff] at h
    have : ε * ((∑ u, |c u|) ^ 2 - T) ≤ ε * ((s - 1) * T) := by
      apply mul_le_mul_of_nonneg_left _ hε0
      linarith
    linarith
  have hD : 0 < 2 + 2 * α ^ 2 * (s : ℝ) := by positivity
  have hkey : (2 + 2 * α ^ 2 * s) * (ε * ((s - 1) * T)) ≤ (2 + 2 * α ^ 2 * s) * QK := by
    have : (2 + 2 * α ^ 2 * s) * (ε * ((s - 1) * T)) = (((s : ℝ) - 1) * ε *
        (2 + 2 * α ^ 2 * s)) * T := by ring
    rw [this]
    calc _ ≤ (1 - α ^ 2) * T := mul_le_mul_of_nonneg_right hmargin hT0
      _ ≤ _ := hlow
  have := le_of_mul_le_mul_left hkey hD
  rw [hsplit]
  linarith

/-- The auxiliary graph of the proof of Lemma 2.2: two distinct vertices of `S` are joined when
they are connected in `G` at distance at most `R`. -/
def nearGraph (S : Finset V) (R : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ u ∈ S ∧ v ∈ S ∧ G.Reachable u v ∧ G.dist u v ≤ R
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.1.symm,
    by rw [dist_comm]; exact h.2.2.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Used in the proof of Lemma 2.2 to bound the radius of a group. -/
lemma nearGraph_walk {S : Finset V} {R : ℕ} {u v : V} (w : (nearGraph G S R).Walk u v) :
    G.Reachable u v ∧ G.dist u v ≤ w.length * R := by
  induction w with
  | nil => simp
  | @cons x y z h p ih =>
    have hr := h.2.2.2.1
    have hd := h.2.2.2.2
    refine ⟨hr.trans ih.1, ?_⟩
    have := hr.dist_triangle_left z
    rw [Walk.length_cons]
    nlinarith [ih.2]

/-- Used in the proof of Lemma 2.2 to bound the radius of a group. -/
lemma nearGraph_support {S : Finset V} {R : ℕ} {u v : V} (w : (nearGraph G S R).Walk u v) :
    ∀ x ∈ w.support, x = u ∨ x ∈ S := by
  induction w with
  | nil => intro x hx; simp at hx; exact Or.inl hx
  | cons h p ih =>
    intro x hx
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · rcases ih x hx with rfl | hx'
      · exact Or.inr h.2.2.1
      · exact Or.inr hx'

/-- The radius of a group of the auxiliary graph, in the proof of Lemma 2.2. -/
lemma nearGraph_reach {S : Finset V} {R : ℕ} {u v : V} (hu : u ∈ S)
    (h : (nearGraph G S R).Reachable u v) :
    G.Reachable u v ∧ G.dist u v ≤ (S.card - 1) * R := by
  classical
  obtain ⟨w⟩ := h
  have hp := w.bypass_isPath
  have hsub : w.bypass.support.toFinset ⊆ S := by
    intro x hx
    rw [List.mem_toFinset] at hx
    rcases nearGraph_support G w.bypass x hx with rfl | hx
    · exact hu
    · exact hx
  have hcard := card_le_card hsub
  rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support] at hcard
  have hw := nearGraph_walk G w.bypass
  refine ⟨hw.1, hw.2.trans (Nat.mul_le_mul_right _ (by omega))⟩

/-- Lemma 2.2 of the written proof, in the form `H[S] ⪰ 0` for `|S| ≤ s`. -/
theorem quad_witness_nonneg [Fintype V] [DecidableEq V] {α : ℝ} {R s N : ℕ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hg : ∀ x (c : G.Walk x x), c.IsCycle → N < c.length)
    (hmargin : ((s : ℝ) - 1) * α ^ (R + 1) * (2 + 2 * α ^ 2 * s) ≤ 1 - α ^ 2)
    (hN : 4 * ((s - 1) * R) ≤ N) (S : Finset V) (hS : S.card ≤ s) (c : V → ℝ)
    (hc : ∀ v ∉ S, c v = 0) :
    0 ≤ ∑ u, ∑ v, c u * witness G α R u v * c v := by
  classical
  induction S using Finset.strongInduction generalizing c with
  | H S ih =>
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · have : ∀ v, c v = 0 := fun v => hc v (notMem_empty v)
    simp [this]
  set A := nearGraph G S R
  set C := S.filter fun v => A.Reachable a v with hCdef
  set D := S.filter fun v => ¬ A.Reachable a v with hDdef
  set c1 : V → ℝ := fun v => if v ∈ C then c v else 0 with hc1
  set c2 : V → ℝ := fun v => if v ∈ C then 0 else c v with hc2
  have hzero : ∀ u v, u ∈ C → v ∉ C → c v ≠ 0 → witness G α R u v = 0 := by
    intro u v hu hv hcv
    have hvS : v ∈ S := by
      by_contra h
      exact hcv (hc v h)
    simp only [hCdef, mem_filter] at hu hv
    unfold witness
    rw [ite_eq_right_iff]
    rintro ⟨hr, hd⟩
    exfalso
    have huv : u ≠ v := by
      rintro rfl
      exact hv ⟨hu.1, hu.2⟩
    exact hv ⟨hvS, hu.2.trans (Adj.reachable ⟨huv, hu.1, hvS, hr, hd⟩)⟩
  have hcross : ∀ u v, c1 u * witness G α R u v * c2 v = 0 ∧
      c2 u * witness G α R u v * c1 v = 0 := by
    intro u v
    constructor
    · simp only [hc1, hc2]
      by_cases hu : u ∈ C
      · by_cases hv : v ∈ C
        · simp [hv]
        · by_cases hcv : c v = 0
          · simp [hv, hcv]
          · simp [hu, hv, hzero u v hu hv hcv]
      · simp [hu]
    · simp only [hc1, hc2]
      by_cases hv : v ∈ C
      · by_cases hu : u ∈ C
        · simp [hu]
        · by_cases hcu : c u = 0
          · simp [hu, hcu]
          · simp [hu, hv, witness_symm G α R v u ▸ hzero v u hv hu hcu]
      · simp [hv]
  have hQ : ∑ u, ∑ v, c u * witness G α R u v * c v =
      ∑ u, ∑ v, c1 u * witness G α R u v * c1 v +
        ∑ u, ∑ v, c2 u * witness G α R u v * c2 v := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    have hu : c u = c1 u + c2 u := by simp only [hc1, hc2]; split_ifs <;> ring
    have hv : c v = c1 v + c2 v := by simp only [hc1, hc2]; split_ifs <;> ring
    rw [hu, hv]
    have := hcross u v
    have e : (c1 u + c2 u) * witness G α R u v * (c1 v + c2 v) =
        c1 u * witness G α R u v * c1 v + c2 u * witness G α R u v * c2 v +
          (c1 u * witness G α R u v * c2 v + c2 u * witness G α R u v * c1 v) := by ring
    rw [e, this.1, this.2]
    ring
  have h1 : 0 ≤ ∑ u, ∑ v, c1 u * witness G α R u v * c1 v := by
    refine quad_witness_nonneg_of_ball G hα0 hα1 hg hmargin hN a C ?_
      ((card_filter_le _ _).trans hS) c1 fun v hv => by simp [hc1, hv]
    intro v hv
    simp only [hCdef, mem_filter] at hv
    have := nearGraph_reach G ha hv.2
    exact ⟨this.1, this.2.trans (Nat.mul_le_mul_right _ (by omega))⟩
  have h2 : 0 ≤ ∑ u, ∑ v, c2 u * witness G α R u v * c2 v := by
    have hDS : D ⊂ S := filter_ssubset.mpr ⟨a, ha, fun h => h (Reachable.refl a)⟩
    refine ih D hDS ((card_filter_le _ _).trans hS) c2 fun v hv => ?_
    simp only [hc2]
    split_ifs with h
    · rfl
    · refine hc v fun hvS => hv ?_
      simp only [hDdef, mem_filter]
      exact ⟨hvS, fun h' => h (by simp only [hCdef, mem_filter]; exact ⟨hvS, h'⟩)⟩
  rw [hQ]
  linarith

end FactorWidthTwoPptChannelCompositions.BaseGraph
