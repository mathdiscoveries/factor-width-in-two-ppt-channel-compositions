/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Encode.Product

/-! # The upper bound

Lemma 3.2(b) of the written proof. Let `X̄ ∈ FW_k` with `k ≥ 2` have diagonal entries at most `1`,
and let `0 < t ≤ 1`, `s ≥ 0`, `2 s² ≤ s`, `α ≤ α' ≤ α + 1`, `κ` a natural number with
`colTot + α + 1 ≤ κ |E_zv|` for every nonzero `E_zv`, and `P̂ ≥ 0` entrywise. Then the product
triple `T = (P̂, V̂, V̂)` lies in `TCP^{max(k, m)}`. The atoms are those of the written proof:
for every block and every vector of a decomposition of `Q' = Q + (α' - α) I` with admissible supports an
atom whose coherence vector is that vector, rescaled by powers of `t` given by integer
potentials; for every vector of the decomposition of `X̄` an atom on the `p` coordinates; and the
identity atoms on the auxiliary coordinates. The remaining population `P̂ - Π` is nonnegative with
zero diagonal, so it is a TCP triple of width `2` (Lemma 1.4(d)). -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.Encode

open Matrix

/-- `√|w|`, the first factor of a real number `w = sx w * sy w` with `sx w ^ 2 = sy w ^ 2`. -/
noncomputable def sx (w : ℝ) : ℝ := Real.sqrt |w|

/-- `w / √|w|`, the second factor of a real number `w = sx w * sy w`. -/
noncomputable def sy (w : ℝ) : ℝ := w / Real.sqrt |w|

/-- Factorization `w = sx w * sy w` of the atom weights of Lemma 3.2(b). -/
theorem sx_mul_sy (w : ℝ) : sx w * sy w = w := by
  rcases eq_or_ne w 0 with rfl | h
  · simp [sx, sy]
  · have : Real.sqrt |w| ≠ 0 := by positivity
    simp only [sx, sy]; field_simp

/-- Factorization `w = sx w * sy w` of the atom weights of Lemma 3.2(b). -/
theorem sx_sq (w : ℝ) : sx w ^ 2 = |w| := Real.sq_sqrt (abs_nonneg w)

/-- Factorization `w = sx w * sy w` of the atom weights of Lemma 3.2(b). -/
theorem sy_sq (w : ℝ) : sy w ^ 2 = |w| := by
  rcases eq_or_ne w 0 with rfl | h
  · simp [sy]
  · have h1 : 0 < |w| := abs_pos.mpr h
    rw [sy, div_pow, Real.sq_sqrt h1.le, ← sq_abs, sq, mul_self_div_self]

/-- Factorization `w = sx w * sy w` of the atom weights of Lemma 3.2(b). -/
theorem sx_zero : sx 0 = 0 := by simp [sx]

/-- Factorization `w = sx w * sy w` of the atom weights of Lemma 3.2(b). -/
theorem sy_zero : sy 0 = 0 := by simp [sy]

/-- Evaluation of the sums over the atoms of Lemma 3.2(b). -/
theorem sum_ite_and_eq {α : Type*} [Fintype α] [DecidableEq α] (b b' : α) (G : α → ℝ) :
    ∑ a, (if b = a ∧ b' = a then G a else 0) = if b = b' then G b else 0 := by
  by_cases h : b = b'
  · subst h; simp
  · have : ∀ a, ¬ (b = a ∧ b' = a) := fun a ha => h (ha.1.trans ha.2.symm)
    simp [this, h]

/-- Evaluation of the sums over the atoms of Lemma 3.2(b). -/
theorem sum_ite_and_eq' {α : Type*} [Fintype α] [DecidableEq α] (b b' : α) (G : α → ℝ) :
    ∑ a, (if a = b ∧ a = b' then G a else 0) = if b = b' then G b else 0 := by
  by_cases h : b = b'
  · subst h; simp
  · have : ∀ a, ¬ (a = b ∧ a = b') := fun a ha => h (ha.1.symm.trans ha.2)
    simp [this, h]

/-- Lemma 3.2(b): products of the squared potential factors of the atoms. -/
theorem sq_zpow_mul {u : ℝ} (hu : 0 < u) (q q' : ℤ) :
    (u ^ q) ^ 2 * (u ^ (-q')) ^ 2 = (u ^ 2) ^ (q - q') := by
  rw [sq, sq, sq, mul_zpow, sub_eq_add_neg, zpow_add₀ hu.ne']; ring

variable (S : Seed) {n : ℕ}

/-- Lemma 3.2(b) of the written proof. -/
theorem encT_inTCP {k : ℕ} (hk : 2 ≤ k) {Xb : Matrix (Fin n) (Fin n) ℝ} (hXk : Xb ∈ GFW (Fin n) k)
    (hX1 : ∀ a, Xb a a ≤ 1) {t α' s : ℝ} (κ : ℕ) (ht : 0 < t) (ht1 : t ≤ 1) (hs : 0 ≤ s)
    (hs2 : 2 * s ^ 2 ≤ s) (hα : S.α ≤ α') (hα1 : α' ≤ S.α + 1)
    (hκ : ∀ z v, S.E z v ≠ 0 → colTot S + S.α + 1 ≤ κ * |(S.E z v : ℝ)|)
    (hPnn : ∀ x y, 0 ≤ (encA S n t s * encD S n Xb t α' s κ) x y) :
    GInTCP (max k S.m) (encA S n t s * encD S n Xb t α' s κ) (encV S Xb α' s)
      (encV S Xb α' s) := by
  classical
  -- the decomposition of `Q'`
  obtain ⟨R, zq, hzq, hQ⟩ := S.Q_mem
  set c := α' - S.α with hc
  have hc0 : 0 ≤ c := by linarith
  set z : Fin R ⊕ Fin S.m → Fin S.m → ℝ :=
    Sum.elim zq (fun l => Pi.single l (Real.sqrt c)) with hz
  have hadm : ∀ ρ, Admissible S.h {i | z ρ i ≠ 0} := fun ρ => by
    rcases ρ with ρ | l
    · exact hzq ρ
    · refine ⟨0, fun u hu v hv huv => ?_⟩
      simp only [hz, Sum.elim_inr, Set.mem_setOf_eq] at hu hv
      have hu' : u = l := by by_contra h; simp [Pi.single_apply, h] at hu
      have hv' : v = l := by by_contra h; simp [Pi.single_apply, h] at hv
      exact absurd (hu'.trans hv'.symm) huv
  have hQ' : ∀ i j, (seedV S.E S.δ + α' • (1 : Matrix (Fin S.m) (Fin S.m) ℝ)) i j =
      ∑ ρ, z ρ i * z ρ j := fun i j => by
    have : seedV S.E S.δ + α' • (1 : Matrix (Fin S.m) (Fin S.m) ℝ) =
        (seedV S.E S.δ + S.α • (1 : Matrix (Fin S.m) (Fin S.m) ℝ)) + c • 1 := by
      rw [hc, sub_smul]; abel
    rw [this, hQ, Fintype.sum_sum_type]
    simp only [Matrix.add_apply, Matrix.sum_apply, vecMulVec_apply, Matrix.smul_apply,
      one_apply, smul_eq_mul, hz, Sum.elim_inl, Sum.elim_inr, Pi.single_apply]
    congr 1
    by_cases hij : i = j
    · subst hij
      simp [Real.mul_self_sqrt hc0]
    · simp [hij]
  choose q hq using hadm
  -- the decomposition of `X̄`
  obtain ⟨r, v, hv, hXv⟩ := hXk
  have hXe : ∀ a b, Xb a b = ∑ ρ, v ρ a * v ρ b := fun a b => by
    rw [hXv]; simp [Matrix.sum_apply, vecMulVec_apply]
  set γ := 2 * s ^ 2 with hγ
  have hγ0 : 0 ≤ γ := by positivity
  set u := Real.sqrt t with hu
  have hu0 : 0 < u := Real.sqrt_pos.mpr ht
  have hu2 : u ^ 2 = t := Real.sq_sqrt ht.le
  -- the three families of atoms
  set X1 : Fin n × (Fin R ⊕ Fin S.m) → Idx n S.m → ℝ := fun aρ => Sum.elim
    (fun bi => if aρ.1 = bi.1 then sx (z aρ.2 bi.2) * u ^ q aρ.2 bi.2 else 0) (fun _ => 0)
    with hX1def
  set Y1 : Fin n × (Fin R ⊕ Fin S.m) → Idx n S.m → ℝ := fun aρ => Sum.elim
    (fun bi => if aρ.1 = bi.1 then sy (z aρ.2 bi.2) * u ^ (-q aρ.2 bi.2) else 0) (fun _ => 0)
    with hY1def
  set X2 : Fin r → Idx n S.m → ℝ := fun ρ => Sum.elim
    (fun bi => if bi.2 = S.p then sx (Real.sqrt γ * v ρ bi.1) else 0) (fun _ => 0) with hX2def
  set Y2 : Fin r → Idx n S.m → ℝ := fun ρ => Sum.elim
    (fun bi => if bi.2 = S.p then sy (Real.sqrt γ * v ρ bi.1) else 0) (fun _ => 0) with hY2def
  set X3 : Fin n × Fin S.m → Idx n S.m → ℝ := fun w x => if x = Sum.inr w then 1 else 0
    with hX3def
  have h1 := GInTCP_real_atoms (max k S.m) X1 Y1 fun aρ => by
    refine le_trans (Finset.card_le_card (t := Finset.univ.image
      fun i => (Sum.inl (aρ.1, i) : Idx n S.m)) fun x hx => ?_) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hX1def, hY1def] at hx
      rcases x with ⟨b, i⟩ | w
      · simp only [Sum.elim_inl] at hx
        have : aρ.1 = b := by by_contra h; simp [h] at hx
        simp [this]
      · simp at hx
    · exact Finset.card_image_le.trans (by simp)
  have h2 := GInTCP_real_atoms (max k S.m) X2 Y2 fun ρ => by
    refine le_trans (Finset.card_le_card (t := (Finset.univ.filter fun b => v ρ b ≠ 0).image
      fun b => (Sum.inl (b, S.p) : Idx n S.m)) fun x hx => ?_) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hX2def, hY2def] at hx
      rcases x with ⟨b, i⟩ | w
      · simp only [Sum.elim_inl] at hx
        have hi : i = S.p := by by_contra h; simp [h] at hx
        have hb : v ρ b ≠ 0 := by
          intro h0; simp [hi, h0, sx_zero, sy_zero] at hx
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨b, hb, by rw [hi]⟩
      · simp at hx
    · exact Finset.card_image_le.trans ((hv ρ).trans (le_max_left _ _))
  have h3 := GInTCP_real_atoms (max k S.m) X3 X3 fun w => by
    refine le_trans (Finset.card_le_card (t := {Sum.inr w}) fun x hx => ?_) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hX3def, or_self] at hx
      simp only [Finset.mem_singleton]
      by_contra h; simp [h] at hx
    · simp only [Finset.card_singleton]; omega
  have hT := GInTCP_add (GInTCP_add h1 h2) h3
  -- the coherences sum to `V̂`
  have hcoh : (Matrix.of fun x y => ∑ s, X1 s x * Y1 s x * (X1 s y * Y1 s y)) +
      (Matrix.of fun x y => ∑ s, X2 s x * Y2 s x * (X2 s y * Y2 s y)) +
      (Matrix.of fun x y => ∑ s, X3 s x * X3 s x * (X3 s y * X3 s y)) = encV S Xb α' s := by
    ext x y
    rcases x with ⟨b, i⟩ | w <;> rcases y with ⟨b', j⟩ | w'
    · simp only [Matrix.add_apply, of_apply, hX1def, hY1def, hX2def, hY2def, hX3def,
        Sum.elim_inl, reduceCtorEq, ite_false, mul_zero, Finset.sum_const_zero, add_zero]
      have e1 : ∀ aρ : Fin n × (Fin R ⊕ Fin S.m),
          (if aρ.1 = b then sx (z aρ.2 i) * u ^ q aρ.2 i else 0) *
            (if aρ.1 = b then sy (z aρ.2 i) * u ^ (-q aρ.2 i) else 0) *
          ((if aρ.1 = b' then sx (z aρ.2 j) * u ^ q aρ.2 j else 0) *
            (if aρ.1 = b' then sy (z aρ.2 j) * u ^ (-q aρ.2 j) else 0)) =
          if aρ.1 = b ∧ aρ.1 = b' then z aρ.2 i * z aρ.2 j else 0 := fun aρ => by
        have hz1 : u ^ q aρ.2 i * u ^ (-q aρ.2 i) = 1 := by
          rw [← zpow_add₀ hu0.ne', add_neg_cancel, zpow_zero]
        have hz2 : u ^ q aρ.2 j * u ^ (-q aρ.2 j) = 1 := by
          rw [← zpow_add₀ hu0.ne', add_neg_cancel, zpow_zero]
        have hA := sx_mul_sy (z aρ.2 i)
        have hB := sx_mul_sy (z aρ.2 j)
        split_ifs <;> first
          | linear_combination (sx (z aρ.2 i) * sy (z aρ.2 i) * (sx (z aρ.2 j) * sy (z aρ.2 j)) *
            (u ^ q aρ.2 j * u ^ (-q aρ.2 j))) * hz1 +
            (sx (z aρ.2 i) * sy (z aρ.2 i) * (sx (z aρ.2 j) * sy (z aρ.2 j))) * hz2 +
            (sx (z aρ.2 j) * sy (z aρ.2 j)) * hA + z aρ.2 i * hB
          | (exfalso; tauto) | simp
      have e2 : ∀ ρ : Fin r,
          (if i = S.p then sx (Real.sqrt γ * v ρ b) else 0) *
            (if i = S.p then sy (Real.sqrt γ * v ρ b) else 0) *
          ((if j = S.p then sx (Real.sqrt γ * v ρ b') else 0) *
            (if j = S.p then sy (Real.sqrt γ * v ρ b') else 0)) =
          if i = S.p ∧ j = S.p then γ * (v ρ b * v ρ b') else 0 := fun ρ => by
        have hA := sx_mul_sy (Real.sqrt γ * v ρ b)
        have hB := sx_mul_sy (Real.sqrt γ * v ρ b')
        have hγ' := Real.mul_self_sqrt hγ0
        split_ifs <;> first
          | linear_combination (sx (Real.sqrt γ * v ρ b') * sy (Real.sqrt γ * v ρ b')) * hA +
            (Real.sqrt γ * v ρ b) * hB + (v ρ b * v ρ b') * hγ'
          | (exfalso; tauto) | simp
      simp only [e1, e2, Fintype.sum_prod_type, Finset.sum_ite_irrel, Finset.sum_const_zero]
      rw [sum_ite_and_eq']
      simp only [encV, fromBlocks_apply₁₁, vMain, of_apply, hQ', hXe, ← hγ, Finset.mul_sum]
    · simp [hX1def, hY1def, hX2def, hY2def, hX3def, encV]
    · simp [hX1def, hY1def, hX2def, hY2def, hX3def, encV]
    · simp only [Matrix.add_apply, of_apply, hX1def, hY1def, hX2def, hY2def, hX3def,
        Sum.elim_inr, mul_zero, Finset.sum_const_zero, zero_add, encV, fromBlocks_apply₂₂,
        Sum.inr.injEq, one_apply]
      simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, eq_comm (a := w)]
      by_cases h : w = w' <;> simp [h, ite_and]
  -- the population `Π` of the atoms
  set Pm : Matrix (Idx n S.m) (Idx n S.m) ℝ :=
    (Matrix.of fun x y => ∑ s, X1 s x ^ 2 * Y1 s y ^ 2) +
      (Matrix.of fun x y => ∑ s, X2 s x ^ 2 * Y2 s y ^ 2) +
      (Matrix.of fun x y => ∑ s, X3 s x ^ 2 * X3 s y ^ 2) with hPm
  have hPm11 : ∀ b i b' j, Pm (Sum.inl (b, i)) (Sum.inl (b', j)) =
      (if b = b' then ∑ ρ, |z ρ i| * (u ^ q ρ i) ^ 2 * (|z ρ j| * (u ^ (-q ρ j)) ^ 2) else 0) +
      (if i = S.p ∧ j = S.p then ∑ ρ, |Real.sqrt γ * v ρ b| * |Real.sqrt γ * v ρ b'| else 0) :=
      fun b i b' j => by
    simp only [hPm, Matrix.add_apply, of_apply, hX1def, hY1def, hX2def, hY2def, hX3def,
      Sum.elim_inl, reduceCtorEq, ite_false, Finset.sum_const_zero, add_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    have e1 : ∀ aρ : Fin n × (Fin R ⊕ Fin S.m),
        (if aρ.1 = b then sx (z aρ.2 i) * u ^ q aρ.2 i else 0) ^ 2 *
          (if aρ.1 = b' then sy (z aρ.2 j) * u ^ (-q aρ.2 j) else 0) ^ 2 =
        if aρ.1 = b ∧ aρ.1 = b' then
          |z aρ.2 i| * (u ^ q aρ.2 i) ^ 2 * (|z aρ.2 j| * (u ^ (-q aρ.2 j)) ^ 2) else 0 :=
        fun aρ => by
      split_ifs <;> first | (exfalso; tauto) | (rw [mul_pow, mul_pow, sx_sq, sy_sq]) | simp
    have e2 : ∀ ρ : Fin r,
        (if i = S.p then sx (Real.sqrt γ * v ρ b) else 0) ^ 2 *
          (if j = S.p then sy (Real.sqrt γ * v ρ b') else 0) ^ 2 =
        if i = S.p ∧ j = S.p then |Real.sqrt γ * v ρ b| * |Real.sqrt γ * v ρ b'| else 0 :=
        fun ρ => by
      split_ifs <;> first | (exfalso; tauto) | (rw [sx_sq, sy_sq]) | simp
    simp only [e1, e2, Fintype.sum_prod_type, Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [sum_ite_and_eq']
  have hPm12 : ∀ x w, Pm (Sum.inl x) (Sum.inr w) = 0 := fun x w => by
    simp [hPm, hX1def, hY1def, hX2def, hY2def, hX3def]
  have hPm21 : ∀ w x, Pm (Sum.inr w) (Sum.inl x) = 0 := fun w x => by
    simp [hPm, hX1def, hY1def, hX2def, hY2def, hX3def]
  have hPm22 : ∀ w w', Pm (Sum.inr w) (Sum.inr w') = if w = w' then 1 else 0 := fun w w' => by
    simp only [hPm, Matrix.add_apply, of_apply, hX1def, hY1def, hX2def, hY2def, hX3def,
      Sum.elim_inr, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      Finset.sum_const_zero, zero_add, Sum.inr.injEq, ite_pow, one_pow]
    simp only [ite_zero_mul_ite_zero, one_mul]
    by_cases h : w = w'
    · subst h; simp
    · simp [h, Ne.symm h]
  -- `Π` has the diagonal of `V̂`
  have hdiag : ∀ x, Pm x x = (encA S n t s * encD S n Xb t α' s κ) x x := fun x => by
    rw [← encV_diag]
    rcases x with ⟨b, i⟩ | w
    · rw [hPm11]
      simp only [ite_true, encV, fromBlocks_apply₁₁, vMain, of_apply, hQ', hXe, and_self]
      congr 1
      · refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [show |z ρ i| * (u ^ q ρ i) ^ 2 * (|z ρ i| * (u ^ (-q ρ i)) ^ 2) =
          (|z ρ i| * |z ρ i|) * ((u ^ q ρ i) ^ 2 * (u ^ (-q ρ i)) ^ 2) by ring,
          sq_zpow_mul hu0, sub_self, zpow_zero, mul_one, abs_mul_abs_self]
      · split_ifs
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [abs_mul_abs_self, show Real.sqrt γ * v ρ b * (Real.sqrt γ * v ρ b) =
            (Real.sqrt γ * Real.sqrt γ) * (v ρ b * v ρ b) by ring, Real.mul_self_sqrt hγ0]
        · rfl
    · rw [hPm22]; simp [encV]
  -- off the diagonal `Π ≤ P̂`
  have hoff : ∀ x y, x ≠ y → Pm x y ≤ (encA S n t s * encD S n Xb t α' s κ) x y := by
    intro x y hxy
    rcases x with ⟨b, i⟩ | w <;> rcases y with ⟨b', j⟩ | w'
    · rw [hPm11, encP_eq, fromBlocks_apply₁₁, Matrix.add_apply]
      by_cases hbb : b = b'
      · subst hbb
        have hij : i ≠ j := fun h => hxy (by rw [h])
        have hnp : ¬ (i = S.p ∧ j = S.p) := fun h => hij (h.1.trans h.2.symm)
        rw [if_pos rfl, if_neg hnp, add_zero, mainAD_same, if_neg hnp, add_zero]
        simp only [encR, of_apply, ite_true, if_neg hij]
        -- the atoms of the blocks
        have hterm : ∀ ρ, |z ρ i| * (u ^ q ρ i) ^ 2 * (|z ρ j| * (u ^ (-q ρ j)) ^ 2) ≤
            |z ρ i| * |z ρ j| * t ^ S.h i j := fun ρ => by
          by_cases hzi : z ρ i = 0
          · simp [hzi]
          by_cases hzj : z ρ j = 0
          · simp [hzj]
          have hh := hq ρ i hzi j hzj hij
          rw [show |z ρ i| * (u ^ q ρ i) ^ 2 * (|z ρ j| * (u ^ (-q ρ j)) ^ 2) =
            |z ρ i| * |z ρ j| * ((u ^ q ρ i) ^ 2 * (u ^ (-q ρ j)) ^ 2) by ring,
            sq_zpow_mul hu0, hu2]
          exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right_of_le_one₀ ht ht1 hh)
            (by positivity)
        have hsum : ∑ ρ, |z ρ i| * |z ρ j| ≤ colTot S + S.α + 1 := by
          have hii := hQ' i i
          have hjj := hQ' j j
          simp only [Matrix.add_apply, seedV, of_apply, ite_true, Matrix.smul_apply,
            one_apply, smul_eq_mul, mul_one] at hii hjj
          have : ∑ ρ, |z ρ i| * |z ρ j| ≤ (∑ ρ, z ρ i * z ρ i + ∑ ρ, z ρ j * z ρ j) / 2 := by
            rw [← Finset.sum_add_distrib, Finset.sum_div]
            refine Finset.sum_le_sum fun ρ _ => ?_
            have := two_mul_le_add_sq |z ρ i| |z ρ j|
            rw [sq_abs, sq_abs] at this
            nlinarith
          rw [← hii, ← hjj] at this
          linarith [col_le_colTot S i, col_le_colTot S j]
        obtain ⟨zz, hzz, hP⟩ := P_ge S ht i j
        have hκ' := hκ zz j hzz
        have htp : 0 < t ^ S.h i j := zpow_pos ht _
        calc ∑ ρ, |z ρ i| * (u ^ q ρ i) ^ 2 * (|z ρ j| * (u ^ (-q ρ j)) ^ 2)
            ≤ ∑ ρ, |z ρ i| * |z ρ j| * t ^ S.h i j := Finset.sum_le_sum fun ρ _ => hterm ρ
          _ = (∑ ρ, |z ρ i| * |z ρ j|) * t ^ S.h i j := by rw [Finset.sum_mul]
          _ ≤ (κ * |(S.E zz j : ℝ)|) * t ^ S.h i j :=
              mul_le_mul_of_nonneg_right (hsum.trans hκ') htp.le
          _ ≤ κ * S.P t i j := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg _)
          _ ≤ S.P t i j + κ * S.P t i j := by linarith [P_nonneg S ht i j]
      · rw [if_neg hbb, zero_add]
        have hR : encR S n Xb t α' s κ (b, i) (b', j) = 0 := by simp [encR, hbb]
        rw [hR, add_zero]
        split_ifs with hp
        · obtain ⟨rfl, rfl⟩ := hp
          refine le_trans ?_ (mainAD_pp_ge S t s ht hs hbb)
          have hb : ∑ ρ, |Real.sqrt γ * v ρ b| * |Real.sqrt γ * v ρ b'| ≤ γ := by
            have hbb' := hXe b b
            have hb'b' := hXe b' b'
            have : ∑ ρ, |Real.sqrt γ * v ρ b| * |Real.sqrt γ * v ρ b'| =
                γ * ∑ ρ, |v ρ b| * |v ρ b'| := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ρ _ => ?_
              rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
              have := Real.mul_self_sqrt hγ0
              linear_combination |v ρ b| * |v ρ b'| * this
            rw [this]
            have h2 : ∑ ρ, |v ρ b| * |v ρ b'| ≤ (Xb b b + Xb b' b') / 2 := by
              rw [hbb', hb'b', ← Finset.sum_add_distrib, Finset.sum_div]
              refine Finset.sum_le_sum fun ρ _ => ?_
              have := two_mul_le_add_sq |v ρ b| |v ρ b'|
              rw [sq_abs, sq_abs] at this
              nlinarith
            have h3 : (Xb b b + Xb b' b') / 2 ≤ 1 := by linarith [hX1 b, hX1 b']
            nlinarith
          linarith
        · have := hPnn (Sum.inl (b, i)) (Sum.inl (b', j))
          rw [encP_eq, fromBlocks_apply₁₁, Matrix.add_apply, hR, add_zero] at this
          exact this
    · rw [hPm12]; exact hPnn _ _
    · rw [hPm21]; exact hPnn _ _
    · have hww : w ≠ w' := fun h => hxy (by rw [h])
      rw [hPm22, if_neg hww]; exact hPnn _ _
  -- the remainder
  set Nr := encA S n t s * encD S n Xb t α' s κ - Pm with hNr
  have hNr0 : ∀ x y, 0 ≤ Nr x y := fun x y => by
    rw [hNr, Matrix.sub_apply, sub_nonneg]
    by_cases h : x = y
    · subst h; exact (hdiag x).le
    · exact hoff x y h
  have hNd : (diagonal fun x => Nr x x) = 0 := by
    ext x y
    simp [diagonal_apply, hNr, hdiag]
  have hN := GInTCP_mono (le_max_of_le_left hk : 2 ≤ max k S.m) (GInTCP_diag Nr hNr0)
  rw [hNd] at hN
  have := GInTCP_add hT hN
  rw [hcoh, add_zero] at this
  convert this using 1
  rw [hNr]; abel

end FactorWidthTwoPptChannelCompositions.Encode
