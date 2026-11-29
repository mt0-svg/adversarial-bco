/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib
public import AdversarialBco.Bit.SelfPos
public import AdversarialBco.Bit.PgBit
public import AdversarialBco.Poly.Df2SIFactsCore

@[expose] public section

/-!
# The position theorem, the leaves of the core

The definitions of the core of the position theorem: the box `triBox` `BX(r, a, b)` of the triangular chart with its
coordinate clip `triClip`, the loss `triLoss` and its subgradient `triV` for a selection `u` of subgradients of the
gauge. The leaves of the core theorem (Bit/TriCore.lean):

* the box: `tri_box_iff` (the box in terms of `μ` and the matrix), `tri_clip_mem`, `tri_clip_nonexp` (the clip is
  a nonexpansive retraction onto the box), `tri_box_convex`, `tri_avg_mem` (averages of points of the box),
  `tri_box_diam` (the diameter), `tri_det` (`det L = ∏ L_ii > 0` on the box), `tri_opNorm` (the operator norm on the
  box);
* the subgradient: `tri_subgrad` (`V` is a subgradient of the loss on the box), `tri_loss_meas`;
* the objective: `tri_gauge` (the gauge of a body containing the unit ball is `1`-Lipschitz and below the norm);
* the row (R): `tri_elo_le` (`e_lo ≤ e_h(ρ_h)`).

Each lemma sits in a namespace
`AdversarialBco.Bit.Aux_<name>` with its helpers, the lemma itself at `AdversarialBco.Bit.<name>`.
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.Frobenius

namespace AdversarialBco.Bit

open AdversarialBco.Poly

variable {d : ℕ}

/-- The lower ends of the box `BX(r, a, b)` on the coordinates of `PgSp d`: `-r` on `μ`, `-b` below the diagonal,
`a` on the diagonal, `0` above it. -/
noncomputable def triLo (r a b : ℝ) : Fin d ⊕ Fin d × Fin d → ℝ :=
  Sum.elim (fun _ => -r) (fun p => if p.2 < p.1 then -b else if p.1 = p.2 then a else 0)

/-- The upper ends of the box: `r` on `μ`, `b` on and below the diagonal, `0` above it. -/
noncomputable def triHi (r b : ℝ) : Fin d ⊕ Fin d × Fin d → ℝ :=
  Sum.elim (fun _ => r) (fun p => if p.2 ≤ p.1 then b else 0)

/-- The box `BX(r, a, b)`: `|μ_i| ≤ r`, `L` lower triangular, `a ≤ L_ii ≤ b`, `|L_ij| ≤ b` for `j < i`. -/
def triBox (d : ℕ) (r a b : ℝ) : Set (PgSp d) := {x | ∀ k, triLo r a b k ≤ x k ∧ x k ≤ triHi r b k}

/-- The coordinate clip onto the box. -/
noncomputable def triClip (r a b : ℝ) (x : PgSp d) : PgSp d :=
  WithLp.toLp 2 fun k => max (triLo r a b k) (min (triHi r b k) (x k))

/-- The loss `l(μ, L; y) = π(μ + L y) - (κ/d) Σ_i log L_ii` of Lemma TRI, for a function `π` (the gauge). -/
noncomputable def triLoss (π : EuclideanSpace ℝ (Fin d) → ℝ) (x : PgSp d) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  π (pgMu x + pgOp x y) - pgKappa / d * ∑ i, Real.log (pgMat x i i)

/-- The subgradient of the subgradient lemma, `V = (u, tril(u yᵀ) - (κ/d) diag(1/L_ii))`, `u = u(μ + L y)`. -/
noncomputable def triV (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : PgSp d)
    (y : EuclideanSpace ℝ (Fin d)) : PgSp d :=
  WithLp.toLp 2 (Sum.elim (fun i => u (pgMu x + pgOp x y) i)
    (fun p => (if p.2 ≤ p.1 then u (pgMu x + pgOp x y) p.1 * y p.2 else 0) -
      (if p.1 = p.2 then pgKappa / d / pgMat x p.1 p.1 else 0)))

end AdversarialBco.Bit

namespace AdversarialBco.Bit.Aux_tri_box_iff


open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.Frobenius
open AdversarialBco.Poly AdversarialBco.Bit

theorem _root_.AdversarialBco.Bit.tri_box_iff {d : ℕ} (r a b : ℝ) (x : PgSp d) :
    x ∈ triBox d r a b ↔
      (∀ i, |pgMu x i| ≤ r) ∧ (∀ i j, i < j → pgMat x i j = 0) ∧ (∀ i, a ≤ pgMat x i i ∧ pgMat x i i ≤ b) ∧
        ∀ i j, j < i → |pgMat x i j| ≤ b := by
  constructor
  · intro h
    have hμ : ∀ i, |(pgMu x).ofLp i| ≤ r := by
      intro i
      have hi := h (Sum.inl i)
      simp [triLo, triHi, Sum.elim] at hi
      rcases hi with ⟨hl, hr⟩
      exact abs_le.mpr ⟨hl, hr⟩
    have hzero : ∀ i j, i < j → pgMat x i j = 0 := by
      intro i j hij
      have hij' := h (Sum.inr (i, j))
      simp [triLo, triHi, Sum.elim] at hij'
      rcases hij' with ⟨hl, hr⟩
      dsimp [pgMat]
      have hji : ¬ (j < i) := lt_asymm hij
      have heq : ¬ (i = j) := ne_of_lt hij
      have hle : ¬ (j ≤ i) := not_le.mpr hij
      rw [if_neg hji, if_neg heq] at hl
      rw [if_neg hle] at hr
      linarith
    have hdiag : ∀ i, a ≤ pgMat x i i ∧ pgMat x i i ≤ b := by
      intro i
      have hi := h (Sum.inr (i, i))
      simp [triLo, triHi, Sum.elim] at hi
      exact hi
    have hbelow : ∀ i j, j < i → |pgMat x i j| ≤ b := by
      intro i j hji
      have hji' := h (Sum.inr (i, j))
      simp [triLo, triHi, Sum.elim] at hji'
      rcases hji' with ⟨hl, hr⟩
      dsimp [pgMat]
      have hle : j ≤ i := le_of_lt hji
      rw [if_pos hji] at hl
      rw [if_pos hle] at hr
      exact abs_le.mpr ⟨hl, hr⟩
    exact ⟨hμ, hzero, hdiag, hbelow⟩
  · intro h
    rcases h with ⟨hμ, hzero, hdiag, hbelow⟩
    intro k
    rcases k with (i | ⟨i, j⟩)
    · -- vector case
      have hi := hμ i
      simp [pgMu] at hi
      rcases abs_le.mp hi with ⟨hl, hr⟩
      simp [triLo, triHi, Sum.elim, hl, hr]
    · -- matrix case
      rcases lt_trichotomy i j with (hij | heq | hji)
      · -- i < j
        have hzero' := hzero i j hij
        dsimp [pgMat] at hzero'
        dsimp [triLo, triHi, Sum.elim]
        have hji' : ¬ (j < i) := lt_asymm hij
        have heq' : ¬ (i = j) := ne_of_lt hij
        have hle' : ¬ (j ≤ i) := not_le.mpr hij
        rw [if_neg hji', if_neg heq', if_neg hle']
        simp [hzero']
      · -- i = j
        subst heq
        have hdiag' := hdiag i
        rcases hdiag' with ⟨hl, hr⟩
        dsimp [pgMat] at hl hr
        dsimp [triLo, triHi, Sum.elim]
        rw [if_neg (lt_irrefl i), if_pos rfl, if_pos (le_refl i)]
        exact ⟨hl, hr⟩
      · -- j < i
        have hbelow' := hbelow i j hji
        rcases abs_le.mp hbelow' with ⟨hl, hr⟩
        dsimp [pgMat] at hl hr
        dsimp [triLo, triHi, Sum.elim]
        have hle' : j ≤ i := le_of_lt hji
        rw [if_pos hji, if_pos hle']
        exact ⟨hl, hr⟩

end AdversarialBco.Bit.Aux_tri_box_iff

namespace AdversarialBco.Bit.Aux_tri_clip_mem


open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.Frobenius
open AdversarialBco.Poly AdversarialBco.Bit

theorem _root_.AdversarialBco.Bit.tri_clip_mem {d : ℕ} (r a b : ℝ) (hr : 0 ≤ r) (hab : a ≤ b) (hb : 0 ≤ b) (x : PgSp d) :
    triClip r a b x ∈ triBox d r a b := by
  unfold triClip triBox
  intro k
  have h_triLo_le_triHi : triLo r a b k ≤ triHi r b k := by
    rcases k with (i | ⟨i, j⟩)
    · simp [triLo, triHi, hr]
    · simp [triLo, triHi]
      by_cases hji : j < i
      · simp [hji]
        have hle : j ≤ i := Nat.le_of_lt hji
        simp [hle]
        linarith
      · simp [hji]
        by_cases hij : i = j
        · simp [hij]
          exact hab
        · simp [hij]
          by_cases hji' : j ≤ i
          · simp [hji']
            linarith
          · simp [hji']
  constructor
  · exact le_max_left _ _
  · apply max_le h_triLo_le_triHi
    exact min_le_left _ _

end AdversarialBco.Bit.Aux_tri_clip_mem

namespace AdversarialBco.Bit.Aux_tri_clip_nonexp


open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.Frobenius
open AdversarialBco.Poly AdversarialBco.Bit

theorem _root_.AdversarialBco.Bit.tri_clip_nonexp {d : ℕ} (r a b : ℝ) (y z : PgSp d) (hz : z ∈ triBox d r a b) :
    ‖triClip r a b y - z‖ ≤ ‖y - z‖ := by
  -- coordinate-wise inequality: for any lo, hi, x, z with lo ≤ z ≤ hi,
  -- |max lo (min hi x) - z| ≤ |x - z|
  have hclip {lo hi x z : ℝ} (hzl : lo ≤ z) (hzh : z ≤ hi) : |max lo (min hi x) - z| ≤ |x - z| := by
    have hlohi : lo ≤ hi := le_trans hzl hzh
    by_cases hxlo : x ≤ lo
    · have hmax : max lo (min hi x) = lo := by
        rw [min_eq_right (le_trans hxlo hlohi)]
        exact max_eq_left hxlo
      have hxz : x ≤ z := le_trans hxlo hzl
      have hgoal : |lo - z| ≤ |x - z| := by
        have hloz : lo - z ≤ 0 := sub_nonpos.mpr hzl
        have hxzz : x - z ≤ 0 := sub_nonpos.mpr hxz
        rw [abs_of_nonpos hloz, abs_of_nonpos hxzz]
        linarith
      rw [hmax]
      exact hgoal
    · by_cases hxhi : hi ≤ x
      · have hmax : max lo (min hi x) = hi := by
          rw [min_eq_left hxhi]
          exact max_eq_right hlohi
        have hzx : z ≤ x := le_trans hzh hxhi
        have hgoal : |hi - z| ≤ |x - z| := by
          have hhiz : 0 ≤ hi - z := sub_nonneg.mpr hzh
          have hxzz : 0 ≤ x - z := sub_nonneg.mpr hzx
          rw [abs_of_nonneg hhiz, abs_of_nonneg hxzz]
          linarith
        rw [hmax]
        exact hgoal
      · have hmax : max lo (min hi x) = x := by
          rw [min_eq_right (le_of_not_ge hxhi)]
          exact max_eq_right (le_of_not_ge hxlo)
        rw [hmax]
  -- get the coordinate-wise bounds from hz
  have hz_bounds (k : Fin d ⊕ Fin d × Fin d) : triLo r a b k ≤ z k ∧ z k ≤ triHi r b k := hz k
  -- square both sides: it suffices to compare squared norms
  have h_sq : ‖triClip r a b y - z‖ ^ 2 ≤ ‖y - z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    -- goal: ∑ i, ‖(triClip r a b y - z).ofLp i‖ ^ 2 ≤ ∑ i, ‖(y - z).ofLp i‖ ^ 2
    refine Finset.sum_le_sum ?_
    intro k _
    -- goal: ‖(triClip r a b y - z).ofLp k‖ ^ 2 ≤ ‖(y - z).ofLp k‖ ^ 2
    -- simplify: (triClip r a b y - z).ofLp k = (triClip r a b y) k - z k
    -- and (y - z).ofLp k = y k - z k
    -- and ‖·‖ on ℝ is |·|
    -- and (triClip r a b y) k = max (triLo r a b k) (min (triHi r b k) (y k))
    have hclip_eq : ‖(triClip r a b y - z).ofLp k‖ ^ 2 = |max (triLo r a b k) (min (triHi r b k) (y k)) - z k| ^ 2 := by
      simp [triClip]
    have hyz_eq : ‖(y - z).ofLp k‖ ^ 2 = |y k - z k| ^ 2 := by
      simp
    rw [hclip_eq, hyz_eq]
    -- goal: |max (triLo r a b k) (min (triHi r b k) (y k)) - z k| ^ 2 ≤ |y k - z k| ^ 2
    have h_abs := hclip (x := y k) (z := z k) (hz_bounds k).1 (hz_bounds k).2
    -- h_abs : |max (triLo r a b k) (min (triHi r b k) (y k)) - z k| ≤ |y k - z k|
    have h_nonneg₁ : 0 ≤ |max (triLo r a b k) (min (triHi r b k) (y k)) - z k| := abs_nonneg _
    have h_nonneg₂ : 0 ≤ |y k - z k| := abs_nonneg _
    nlinarith
  -- convert squared inequality back to norm inequality
  have h_nonneg₁ : 0 ≤ ‖triClip r a b y - z‖ := norm_nonneg _
  have h_nonneg₂ : 0 ≤ ‖y - z‖ := norm_nonneg _
  nlinarith

end AdversarialBco.Bit.Aux_tri_clip_nonexp

namespace AdversarialBco.Bit.Aux_tri_box_convex


open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.Frobenius
open AdversarialBco.Poly AdversarialBco.Bit

theorem _root_.AdversarialBco.Bit.tri_box_convex (d : ℕ) (r a b : ℝ) : Convex ℝ (triBox d r a b) := by
  rw [convex_iff_add_mem]
  intro x hx y hy c d hc hd hsum k
  rcases hx k with ⟨hxlo, hxhi⟩
  rcases hy k with ⟨hylo, hyhi⟩
  have hlo : triLo r a b k ≤ (c • x + d • y) k := by
    calc
      triLo r a b k = (c + d) * triLo r a b k := by
        rw [hsum, one_mul]
      _ = c * triLo r a b k + d * triLo r a b k := by ring
      _ ≤ c * (x k) + d * (y k) := by
        nlinarith
      _ = (c • x + d • y) k := by
        simp [smul_eq_mul]
  have hhi : (c • x + d • y) k ≤ triHi r b k := by
    calc
      (c • x + d • y) k = c * (x k) + d * (y k) := by
        simp [smul_eq_mul]
      _ ≤ c * triHi r b k + d * triHi r b k := by
        nlinarith
      _ = (c + d) * triHi r b k := by ring
      _ = triHi r b k := by
        rw [hsum, one_mul]
  exact ⟨hlo, hhi⟩

end AdversarialBco.Bit.Aux_tri_box_convex

namespace AdversarialBco.Bit.Aux_tri_avg_mem


open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.Frobenius
open AdversarialBco.Poly AdversarialBco.Bit

theorem _root_.AdversarialBco.Bit.tri_avg_mem {d : ℕ} (r a b : ℝ) (N : ℕ) (hN : 0 < N) (x : ℕ → PgSp d)
    (hx : ∀ t, x t ∈ triBox d r a b) : ((N : ℝ)⁻¹ • ∑ t ∈ Finset.range N, x t) ∈ triBox d r a b := by
  intro k
  have hlo : ∀ t, triLo r a b k ≤ x t k := by
    intro t
    exact ((hx t) k).1
  have hhi : ∀ t, x t k ≤ triHi r b k := by
    intro t
    exact ((hx t) k).2
  have hsum_lo : (N : ℝ) • triLo r a b k ≤ ∑ t ∈ Finset.range N, x t k := by
    calc
      (N : ℝ) • triLo r a b k = ∑ t ∈ Finset.range N, triLo r a b k := by
        simp [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range N, x t k := Finset.sum_le_sum fun t _ => hlo t
  have hsum_hi : ∑ t ∈ Finset.range N, x t k ≤ (N : ℝ) • triHi r b k := by
    calc
      ∑ t ∈ Finset.range N, x t k ≤ ∑ t ∈ Finset.range N, triHi r b k :=
        Finset.sum_le_sum fun t _ => hhi t
      _ = (N : ℝ) • triHi r b k := by
        simp [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hpos_ne : (N : ℝ) ≠ 0 := by linarith
  have h_mul_inv : (N : ℝ)⁻¹ * (N : ℝ) = 1 := by field_simp [hpos_ne]
  have h_lower : triLo r a b k ≤ ((N : ℝ)⁻¹ • ∑ t ∈ Finset.range N, x t) k := by
    calc
      triLo r a b k = ((N : ℝ)⁻¹ * (N : ℝ)) • triLo r a b k := by
        rw [h_mul_inv, one_smul]
      _ = (N : ℝ)⁻¹ • ((N : ℝ) • triLo r a b k) := by rw [← smul_smul]
      _ ≤ (N : ℝ)⁻¹ • (∑ t ∈ Finset.range N, x t k) := by gcongr
      _ = ((N : ℝ)⁻¹ • ∑ t ∈ Finset.range N, x t) k := by
        simp [PiLp.smul_apply, Finset.sum_apply]
  have h_upper : ((N : ℝ)⁻¹ • ∑ t ∈ Finset.range N, x t) k ≤ triHi r b k := by
    calc
      ((N : ℝ)⁻¹ • ∑ t ∈ Finset.range N, x t) k = (N : ℝ)⁻¹ • (∑ t ∈ Finset.range N, x t) k := by
        simp [PiLp.smul_apply]
      _ = (N : ℝ)⁻¹ • (∑ t ∈ Finset.range N, x t k) := by simp [Finset.sum_apply]
      _ ≤ (N : ℝ)⁻¹ • ((N : ℝ) • triHi r b k) := by gcongr
      _ = ((N : ℝ)⁻¹ * (N : ℝ)) • triHi r b k := by rw [smul_smul]
      _ = 1 • triHi r b k := by simp [h_mul_inv]
      _ = triHi r b k := by simp
  exact And.intro h_lower h_upper


end AdversarialBco.Bit.Aux_tri_avg_mem

namespace AdversarialBco.Bit.Aux_tri_box_diam


open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.Frobenius
open AdversarialBco.Poly AdversarialBco.Bit

-- Helper lemma: sum of i.val over Fin d
private lemma sum_fin_val (d : ℕ) : (∑ i : Fin d, (i : ℝ)) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
  induction' d with d ih
  · simp
  · rw [Fin.sum_univ_succ]
    simp [Fin.val_succ]
    simp_rw [Finset.sum_add_distrib]
    have h_sum_one : (∑ i : Fin d, (1 : ℝ)) = (d : ℝ) := by simp
    rw [h_sum_one, ih]
    ring

-- Helper lemma: cardinality of {j | j < i} in Fin d
private lemma card_filter_lt_eq_val {d : ℕ} (i : Fin d) :
    ((Finset.univ : Finset (Fin d)).filter (fun j => j < i)).card = i.val := by
  simpa using Fin.card_filter_val_lt (n := d) (m := i.val)

-- Helper lemma: sum of cardinalities
private lemma card_filter_lt_sum (d : ℕ) :
    (∑ i : Fin d, ((Finset.univ : Finset (Fin d)).filter (fun j => j < i)).card : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
  simp [card_filter_lt_eq_val, sum_fin_val]

-- Helper lemma: tri_box_iff characterization
private lemma tri_box_iff {d : ℕ} (r a b : ℝ) (x : PgSp d) :
    x ∈ triBox d r a b ↔
      (∀ i, |pgMu x i| ≤ r) ∧ (∀ i j, i < j → pgMat x i j = 0) ∧ (∀ i, a ≤ pgMat x i i ∧ pgMat x i i ≤ b) ∧
        ∀ i j, j < i → |pgMat x i j| ≤ b := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      have hx := h (Sum.inl i)
      unfold triLo triHi at hx
      simp at hx
      rcases hx with ⟨hl, hr⟩
      exact abs_le.mpr ⟨hl, hr⟩
    · intro i j hij
      have htriLo : triLo r a b (Sum.inr (i, j)) = 0 := by
        dsimp [triLo]
        have h_not_ji : ¬ j < i := by
          intro hji; have := lt_trans hij hji; exact lt_irrefl _ this
        have h_ne : i ≠ j := by
          intro heq; have : i < i := heq ▸ hij; exact lt_irrefl _ this
        simp [h_not_ji, h_ne]
      have htriHi : triHi r b (Sum.inr (i, j)) = 0 := by
        dsimp [triHi]
        have h_not_ji_le : ¬ j ≤ i := by
          intro hji_le; have := lt_of_lt_of_le hij hji_le; exact lt_irrefl _ this
        simp [h_not_ji_le]
      have hx := h (Sum.inr (i, j))
      rw [htriLo, htriHi] at hx
      rcases hx with ⟨hl, hr⟩
      have heq : x (Sum.inr (i, j)) = 0 := by linarith
      dsimp [pgMat]
      rw [heq]
    · intro i
      have htriLo : triLo r a b (Sum.inr (i, i)) = a := by
        dsimp [triLo]
        simp
      have htriHi : triHi r b (Sum.inr (i, i)) = b := by
        dsimp [triHi]
        simp
      have hx := h (Sum.inr (i, i))
      rw [htriLo, htriHi] at hx
      rcases hx with ⟨hl, hr⟩
      dsimp [pgMat]
      exact ⟨hl, hr⟩
    · intro i j hji
      have htriLo : triLo r a b (Sum.inr (i, j)) = -b := by
        dsimp [triLo]
        simp [hji]
      have htriHi : triHi r b (Sum.inr (i, j)) = b := by
        dsimp [triHi]
        simp [le_of_lt hji]
      have hx := h (Sum.inr (i, j))
      rw [htriLo, htriHi] at hx
      rcases hx with ⟨hl, hr⟩
      dsimp [pgMat]
      exact abs_le.mpr ⟨hl, hr⟩
  · intro ⟨hμ, hL, hdiag, hoff⟩
    intro k
    rcases k with (i | ⟨i, j⟩)
    · -- k = Sum.inl i
      have hi := hμ i
      dsimp [triLo, triHi, pgMu] at hi ⊢
      exact abs_le.mp hi
    · -- k = Sum.inr (i, j)
      dsimp [triLo, triHi, pgMat]
      by_cases hji : j < i
      · -- j < i
        simp [hji, le_of_lt hji]
        have h := hoff i j hji
        dsimp [pgMat] at h
        exact abs_le.mp h
      · -- ¬ j < i
        have hle : i ≤ j := le_of_not_gt hji
        by_cases heq : i = j
        · -- i = j
          subst heq
          simp
          have h := hdiag i
          dsimp [pgMat] at h
          exact h
        · -- i ≠ j
          have hij : i < j := Ne.lt_of_le heq hle
          have h_not_ji_le : ¬ j ≤ i := by
            intro hji_le
            have := lt_of_lt_of_le hij hji_le
            exact lt_irrefl _ this
          simp [hji, heq, h_not_ji_le]
          have h := hL i j hij
          dsimp [pgMat] at h
          rw [h]
          exact ⟨by norm_num, by norm_num⟩

-- Helper lemma: sp_box_diam bound
private lemma sp_box_diam {d : ℕ} (r a b : ℝ) (μ μ' : Fin d → ℝ) (L L' : Matrix (Fin d) (Fin d) ℝ)
    (hμ : ∀ i, |μ i| ≤ r) (hμ' : ∀ i, |μ' i| ≤ r)
    (hL : ∀ i j, i < j → L i j = 0) (hL' : ∀ i j, i < j → L' i j = 0)
    (hdiag : ∀ i, a ≤ L i i ∧ L i i ≤ b) (hdiag' : ∀ i, a ≤ L' i i ∧ L' i i ≤ b)
    (hoff : ∀ i j, j < i → |L i j| ≤ b) (hoff' : ∀ i j, j < i → |L' i j| ≤ b) :
    ∑ i, (μ i - μ' i) ^ 2 + ∑ i, ∑ j, (L i j - L' i j) ^ 2 ≤
      4 * d * r ^ 2 + d * (b - a) ^ 2 + 2 * d * (d - 1) * b ^ 2 := by
  -- Part 1: bound the μ sum
  have hμsum : ∑ i : Fin d, (μ i - μ' i) ^ 2 ≤ 4 * (d : ℝ) * r ^ 2 := by
    calc
      ∑ i : Fin d, (μ i - μ' i) ^ 2 ≤ ∑ i : Fin d, (2 * r) ^ 2 := by
        refine Finset.sum_le_sum ?_
        intro i hi
        have hiμ : |μ i| ≤ r := hμ i
        have hiμ' : |μ' i| ≤ r := hμ' i
        have hbound : |μ i - μ' i| ≤ 2 * r := by
          have h := abs_sub (μ i) (μ' i)
          have hsum : |μ i| + |μ' i| ≤ 2 * r := by linarith
          linarith
        have h_abs_sq : (μ i - μ' i) ^ 2 = |μ i - μ' i| ^ 2 := by
          simpa using (sq_abs (μ i - μ' i)).symm
        rw [h_abs_sq]
        have h_nonneg_abs : 0 ≤ |μ i - μ' i| := abs_nonneg _
        nlinarith
      _ = (d : ℝ) * ((2 * r) ^ 2) := by simp
      _ = 4 * (d : ℝ) * r ^ 2 := by ring
  -- Part 2: bound the matrix sum using pointwise inequality
  have hLsum : ∑ i : Fin d, ∑ j : Fin d, (L i j - L' i j) ^ 2 ≤ (d : ℝ) * (b - a) ^ 2 + 2 * (d : ℝ) * ((d : ℝ) - 1) * b ^ 2 := by
    have h_pointwise : ∀ i j : Fin d, (L i j - L' i j) ^ 2 ≤
        (if i = j then (b - a) ^ 2 else 0) + (if j < i then (2 * b) ^ 2 else 0) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        have hdi := hdiag i
        have hdi' := hdiag' i
        rcases hdi with ⟨hlo, hhi⟩
        rcases hdi' with ⟨hlo', hhi'⟩
        have hbound : |L i i - L' i i| ≤ b - a := by
          have h_low : -(b - a) ≤ L i i - L' i i := by linarith
          have h_high : L i i - L' i i ≤ b - a := by linarith
          exact abs_le.mpr ⟨h_low, h_high⟩
        have h_abs_sq : (L i i - L' i i) ^ 2 = |L i i - L' i i| ^ 2 := by
          simpa using (sq_abs (L i i - L' i i)).symm
        rw [h_abs_sq]
        simp
        have h_nonneg_abs : 0 ≤ |L i i - L' i i| := abs_nonneg _
        nlinarith
      · by_cases hlt : i < j
        · -- i < j: both L and L' are zero
          have hLij : L i j = 0 := hL i j hlt
          have hL'ij : L' i j = 0 := hL' i j hlt
          have h_not_ji : ¬ j < i := by
            intro hji; have := lt_trans hlt hji; exact lt_irrefl _ this
          simp [hLij, hL'ij, hij, hlt, h_not_ji]
        · -- ¬ i < j and i ≠ j, so j < i
          have hle : j ≤ i := le_of_not_gt hlt
          have hji : j < i := Ne.lt_of_le (Ne.symm hij) hle
          have hLbound : |L i j| ≤ b := hoff i j hji
          have hL'bound : |L' i j| ≤ b := hoff' i j hji
          have hbound : |L i j - L' i j| ≤ 2 * b := by
            have h := abs_sub (L i j) (L' i j)
            have hsum : |L i j| + |L' i j| ≤ 2 * b := by linarith
            linarith
          have h_abs_sq : (L i j - L' i j) ^ 2 = |L i j - L' i j| ^ 2 := by
            simpa using (sq_abs (L i j - L' i j)).symm
          rw [h_abs_sq]
          simp [hij, hji]
          have h_nonneg_abs : 0 ≤ |L i j - L' i j| := abs_nonneg _
          nlinarith
    have h_sum : (∑ i : Fin d, ∑ j : Fin d, (L i j - L' i j) ^ 2) ≤
        (∑ i : Fin d, ∑ j : Fin d, ((if i = j then (b - a) ^ 2 else 0) + (if j < i then (2 * b) ^ 2 else 0))) :=
      Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => h_pointwise i j))
    have h_rhs : (∑ i : Fin d, ∑ j : Fin d, ((if i = j then (b - a) ^ 2 else 0) + (if j < i then (2 * b) ^ 2 else 0))) =
        (d : ℝ) * (b - a) ^ 2 + 2 * (d : ℝ) * ((d : ℝ) - 1) * b ^ 2 := by
      -- Split the outer sum
      simp_rw [Finset.sum_add_distrib]
      -- Now: (∑ i, ∑ j, if i=j then ...) + (∑ i, ∑ j, if j<i then ...) = ...
      have h_diag : (∑ i : Fin d, ∑ j : Fin d, (if i = j then (b - a) ^ 2 else 0)) = (d : ℝ) * (b - a) ^ 2 := by
        simp
      have h_lower : (∑ i : Fin d, ∑ j : Fin d, (if j < i then (2 * b) ^ 2 else 0)) = 2 * (d : ℝ) * ((d : ℝ) - 1) * b ^ 2 := by
        calc
          (∑ i : Fin d, ∑ j : Fin d, (if j < i then (2 * b) ^ 2 else 0)) =
              (∑ i : Fin d, ((2 * b) ^ 2 * (((Finset.univ : Finset (Fin d)).filter (fun j => j < i)).card : ℝ))) := by
            refine Finset.sum_congr rfl (fun i hi => ?_)
            rw [← Finset.sum_filter]
            simp [mul_comm]
          _ = (2 * b) ^ 2 * (∑ i : Fin d, ((Finset.univ : Finset (Fin d)).filter (fun j => j < i)).card : ℝ) := by
            simp [Finset.mul_sum]
          _ = (2 * b) ^ 2 * ((d : ℝ) * ((d : ℝ) - 1) / 2) := by rw [card_filter_lt_sum]
          _ = 2 * (d : ℝ) * ((d : ℝ) - 1) * b ^ 2 := by ring
      rw [h_diag, h_lower]
    linarith
  -- Combine μ sum and matrix sum
  have h_total := add_le_add hμsum hLsum
  linarith

theorem _root_.AdversarialBco.Bit.tri_box_diam {d : ℕ} (r a b Δ : ℝ) (hΔ0 : 0 ≤ Δ)
    (hΔ : 4 * d * r ^ 2 + d * (b - a) ^ 2 + 2 * d * (d - 1) * b ^ 2 ≤ Δ ^ 2) (x x' : PgSp d)
    (hx : x ∈ triBox d r a b) (hx' : x' ∈ triBox d r a b) : ‖x - x'‖ ≤ Δ := by
  -- Get the characterization of membership
  have hx_iff := (tri_box_iff r a b x).mp hx
  have hx'_iff := (tri_box_iff r a b x').mp hx'
  rcases hx_iff with ⟨hμ, hL, hdiag, hoff⟩
  rcases hx'_iff with ⟨hμ', hL', hdiag', hoff'⟩
  -- Norm decomposition: ‖x - x'‖^2 = ‖pgMu (x - x')‖^2 + ∑ i, ∑ j, pgMat (x - x') i j ^ 2
  have h_norm_sq : ‖x - x'‖ ^ 2 = ‖pgMu (x - x')‖ ^ 2 + ∑ i, ∑ j, pgMat (x - x') i j ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq (x - x')
    rw [Fintype.sum_sum_type] at h
    have h1 : (∑ a₁ : Fin d, ‖(x - x').ofLp (Sum.inl a₁)‖ ^ 2) = ‖pgMu (x - x')‖ ^ 2 := by
      have h_pgMu := EuclideanSpace.norm_sq_eq (pgMu (x - x'))
      simpa [pgMu] using h_pgMu.symm
    have h2 : (∑ a₂ : Fin d × Fin d, ‖(x - x').ofLp (Sum.inr a₂)‖ ^ 2) = ∑ i, ∑ j, pgMat (x - x') i j ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp [pgMat]
    rw [h1, h2] at h
    exact h
  -- Express pgMu (x - x') and pgMat (x - x') in terms of x and x'
  have h_pgMu_sub : pgMu (x - x') = pgMu x - pgMu x' := by
    ext i
    simp [pgMu]
  have h_pgMat_sub : pgMat (x - x') = pgMat x - pgMat x' := by
    ext i j
    simp [pgMat]
  rw [h_pgMu_sub, h_pgMat_sub] at h_norm_sq
  -- Now h_norm_sq: ‖x - x'‖^2 = ‖pgMu x - pgMu x'‖^2 + ∑ i, ∑ j, (pgMat x i j - pgMat x' i j)^2
  -- Use EuclideanSpace.norm_sq_eq for pgMu x - pgMu x'
  have h_pgMu_norm_sq : ‖pgMu x - pgMu x'‖ ^ 2 = ∑ i, (pgMu x i - pgMu x' i) ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq (pgMu x - pgMu x')
    simpa using h
  rw [h_pgMu_norm_sq] at h_norm_sq
  -- Now h_norm_sq: ‖x - x'‖^2 = ∑ i, (pgMu x i - pgMu x' i)^2 + ∑ i, ∑ j, (pgMat x i j - pgMat x' i j)^2
  -- Apply sp_box_diam
  have h_bound : ∑ i, (pgMu x i - pgMu x' i) ^ 2 + ∑ i, ∑ j, (pgMat x i j - pgMat x' i j) ^ 2 ≤
      4 * d * r ^ 2 + d * (b - a) ^ 2 + 2 * d * (d - 1) * b ^ 2 :=
    sp_box_diam r a b (pgMu x) (pgMu x') (pgMat x) (pgMat x')
      hμ hμ' hL hL' hdiag hdiag' hoff hoff'
  -- Combine with hΔ
  have h_sq_le : ‖x - x'‖ ^ 2 ≤ Δ ^ 2 := by
    rw [h_norm_sq]
    apply le_trans h_bound
    exact hΔ
  -- From ‖x - x'‖^2 ≤ Δ^2 and 0 ≤ Δ, 0 ≤ ‖x - x'‖, deduce ‖x - x'‖ ≤ Δ
  have h_norm_nonneg : 0 ≤ ‖x - x'‖ := norm_nonneg _
  exact (pow_le_pow_iff_left₀ h_norm_nonneg hΔ0 (by norm_num : 2 ≠ 0)).mp h_sq_le

end AdversarialBco.Bit.Aux_tri_box_diam

namespace AdversarialBco.Bit.Aux_tri_det


open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.Frobenius
open AdversarialBco.Poly AdversarialBco.Bit

theorem _root_.AdversarialBco.Bit.tri_det {d : ℕ} (r a b : ℝ) (ha : 0 < a) (x : PgSp d) (hx : x ∈ triBox d r a b) :
    (pgMat x).det = ∏ i, pgMat x i i ∧ 0 < (pgMat x).det ∧
      Real.log |(pgMat x).det| = ∑ i, Real.log (pgMat x i i) := by
  have hbox := (tri_box_iff r a b x).mp hx
  rcases hbox with ⟨h_mu_bound, h_lower_tri, h_diag, h_upper⟩
  have h_lower : (pgMat x).IsLowerTriangular := by
    intro i j h
    have : i < j := by
      simpa [OrderDual.toDual_lt_toDual] using h
    exact h_lower_tri i j this
  have h_det_formula : (pgMat x).det = ∏ i : Fin d, pgMat x i i :=
    det_of_isLowerTriangular _ h_lower
  have h_pos_diag : ∀ i, 0 < pgMat x i i := by
    intro i
    have ha_le : a ≤ pgMat x i i := (h_diag i).1
    linarith
  have h_prod_pos : 0 < ∏ i : Fin d, pgMat x i i :=
    Finset.prod_pos fun i _ => h_pos_diag i
  have h_det_pos : 0 < (pgMat x).det := by
    rw [h_det_formula]
    exact h_prod_pos
  have h_log_eq : Real.log |(pgMat x).det| = ∑ i : Fin d, Real.log (pgMat x i i) := by
    rw [abs_of_pos h_det_pos, h_det_formula]
    refine Real.log_prod (fun i hi => ?_)
    exact ne_of_gt (h_pos_diag i)
  exact And.intro h_det_formula (And.intro h_det_pos h_log_eq)

end AdversarialBco.Bit.Aux_tri_det

namespace AdversarialBco.Bit.Aux_tri_opNorm


open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.Frobenius
open AdversarialBco.Poly AdversarialBco.Bit

-- Helper lemma: sum of (i.val + 1) over Fin d equals d*(d+1)/2
theorem sum_triangular (d : ℕ) : (∑ i : Fin d, ((i.val : ℝ) + 1)) = (d : ℝ) * ((d : ℝ) + 1) / 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last, ih]
    push_cast; ring

-- Helper lemma: number of j ≤ i is i.val + 1
theorem sum_ite_le {d : ℕ} (i : Fin d) : (∑ j : Fin d, if j ≤ i then (1 : ℝ) else 0) = (i.val : ℝ) + 1 := by
  rw [Finset.sum_boole]
  have h : (Finset.univ.filter (fun j : Fin d => j ≤ i)) = Finset.Iic i := by ext j; simp
  rw [h, Fin.card_Iic]; push_cast; ring

theorem _root_.AdversarialBco.Bit.tri_opNorm {d : ℕ} (r a b : ℝ) (ha : 0 ≤ a) (x : PgSp d) (hx : x ∈ triBox d r a b) :
    ‖pgOp x‖ ≤ b * Real.sqrt (d * (d + 1) / 2) := by
  by_cases hd0 : d = 0
  · subst hd0; simp [PgSp, pgOp]
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  have h0 : Fin d := ⟨0, hd_pos⟩
  rcases (tri_box_iff r a b x).mp hx with ⟨hμ, hzero, hdiag, hbelow⟩
  have hb_nonneg : 0 ≤ b := by
    have hle : a ≤ b := (hdiag h0).1.trans (hdiag h0).2
    linarith
  -- Step 1: Bound the operator norm by the Frobenius norm
  have h_op_le_frob : ‖pgOp x‖ ≤ ‖pgMat x‖ := by
    refine ContinuousLinearMap.opNorm_le_bound' (pgOp x) (norm_nonneg _) ?_
    intro v hv
    -- Express v as WithLp.toLp 2 (WithLp.ofLp v) to use the matrix-vector formula
    have hv_eq : v = WithLp.toLp 2 (WithLp.ofLp v) := by simp
    rw [hv_eq]
    dsimp [pgOp]
    rw [Matrix.toEuclideanCLM_toLp]
    -- Goal: ‖WithLp.toLp 2 (pgMat x *ᵥ (WithLp.ofLp v))‖ ≤ ‖pgMat x‖ * ‖v‖
    -- Use squared norms to avoid square roots
    have h_sq : ‖WithLp.toLp 2 (pgMat x *ᵥ (WithLp.ofLp v))‖ ^ 2 ≤ (‖pgMat x‖ * ‖v‖) ^ 2 := by
      -- First, compute the Frobenius norm squared
      have h_frob_sq : ‖pgMat x‖ ^ 2 = ∑ i, ∑ j, ((pgMat x) i j) ^ 2 := by
        rw [frobenius_norm_def]
        have h_nonneg : 0 ≤ ∑ i, ∑ j, ‖pgMat x i j‖ ^ (2 : ℝ) :=
          Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
            have : 0 ≤ ‖pgMat x i j‖ := norm_nonneg _
            exact Real.rpow_nonneg this (2 : ℝ)
        calc
          ((∑ i, ∑ j, ‖pgMat x i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2
              = (Real.sqrt (∑ i, ∑ j, ‖pgMat x i j‖ ^ (2 : ℝ))) ^ 2 := by rw [Real.sqrt_eq_rpow]
          _ = ∑ i, ∑ j, ‖pgMat x i j‖ ^ (2 : ℝ) := Real.sq_sqrt h_nonneg
          _ = ∑ i, ∑ j, ((pgMat x) i j) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [Real.norm_eq_abs, sq_abs]
      calc
        ‖WithLp.toLp 2 (pgMat x *ᵥ (WithLp.ofLp v))‖ ^ 2
            = ∑ i, ‖(WithLp.toLp 2 (pgMat x *ᵥ (WithLp.ofLp v))).ofLp i‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
        _ = ∑ i, ((pgMat x *ᵥ (WithLp.ofLp v)) i) ^ 2 := by simp
        _ = ∑ i, (∑ j, (pgMat x) i j * (WithLp.ofLp v) j) ^ 2 := by
          simp [Matrix.mulVec, dotProduct]
        _ ≤ ∑ i, ((∑ j, ((pgMat x) i j) ^ 2) * (∑ j, (WithLp.ofLp v) j ^ 2)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h_cauchy := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
            (fun j => (pgMat x) i j) (WithLp.ofLp v)
          simpa using h_cauchy
        _ = (∑ i, ∑ j, ((pgMat x) i j) ^ 2) * (∑ j, (WithLp.ofLp v) j ^ 2) := by
          rw [Finset.sum_mul]
        _ = ‖pgMat x‖ ^ 2 * (∑ j, (WithLp.ofLp v) j ^ 2) := by rw [h_frob_sq]
        _ = ‖pgMat x‖ ^ 2 * ‖v‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          simp
        _ = (‖pgMat x‖ * ‖v‖) ^ 2 := by ring
    have h_nonneg_left : 0 ≤ ‖WithLp.toLp 2 (pgMat x *ᵥ (WithLp.ofLp v))‖ := norm_nonneg _
    have h_nonneg_right : 0 ≤ ‖pgMat x‖ * ‖v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith
  -- Step 2: Bound the Frobenius norm
  have h_frob_le : ‖pgMat x‖ ≤ b * Real.sqrt (d * (d + 1) / 2) := by
    -- From frobenius_norm_def: ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℝ)
    have h_frob_sq : ‖pgMat x‖ ^ 2 = ∑ i, ∑ j, ‖pgMat x i j‖ ^ (2 : ℝ) := by
      rw [frobenius_norm_def]
      have h_nonneg : 0 ≤ ∑ i, ∑ j, ‖pgMat x i j‖ ^ (2 : ℝ) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
          have : 0 ≤ ‖pgMat x i j‖ := norm_nonneg _
          exact Real.rpow_nonneg this (2 : ℝ)
      calc
        ((∑ i, ∑ j, ‖pgMat x i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2
            = (Real.sqrt (∑ i, ∑ j, ‖pgMat x i j‖ ^ (2 : ℝ))) ^ 2 := by rw [Real.sqrt_eq_rpow]
        _ = ∑ i, ∑ j, ‖pgMat x i j‖ ^ (2 : ℝ) := Real.sq_sqrt h_nonneg
    -- Bound each entry by b
    have h_entry_le : ∀ (i j : Fin d), ‖pgMat x i j‖ ≤ b := by
      intro i j
      by_cases hij : i < j
      · simp [hzero i j hij, hb_nonneg]
      · -- ¬ i < j, so j ≤ i
        have hji : j ≤ i := le_of_not_gt hij
        by_cases hji_lt : j < i
        · -- j < i
          rw [Real.norm_eq_abs]
          exact hbelow i j hji_lt
        · -- ¬ j < i, so j = i
          have heq : j = i := le_antisymm hji (le_of_not_gt hji_lt)
          -- Use rw instead of subst to avoid clearing i
          rw [heq]
          have ha0 := (hdiag i).1
          have ha1 := (hdiag i).2
          have h_nonneg_pg : 0 ≤ pgMat x i i := by linarith
          rw [Real.norm_eq_abs, abs_of_nonneg h_nonneg_pg]
          exact ha1
    -- Pointwise bound: ‖pgMat x i j‖ ^ (2 : ℝ) ≤ (if j ≤ i then b ^ 2 else 0)
    have h_pointwise : ∀ (i j : Fin d), ‖pgMat x i j‖ ^ (2 : ℝ) ≤ (if j ≤ i then b ^ (2 : ℝ) else 0) := by
      intro i j
      by_cases hji : j ≤ i
      · simp [hji]
        have h_le := h_entry_le i j
        have h_nonneg_entry : 0 ≤ ‖pgMat x i j‖ := norm_nonneg _
        have h_sq_le : ‖pgMat x i j‖ ^ 2 ≤ b ^ 2 := by
          nlinarith
        simpa [Real.rpow_two] using h_sq_le
      · simp [hji]
        have hij : i < j := by
          by_contra h
          exact hji (le_of_not_gt h)
        simp [hzero i j hij]
    -- Now bound the double sum
    have h_sum_le : ∑ i, ∑ j, ‖pgMat x i j‖ ^ (2 : ℝ) ≤ b ^ 2 * (d * (d + 1) / 2) := by
      calc
        ∑ i, ∑ j, ‖pgMat x i j‖ ^ (2 : ℝ) ≤ ∑ i, ∑ j, (if j ≤ i then b ^ (2 : ℝ) else 0) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h_pointwise i j
        _ = ∑ i : Fin d, (∑ j, (if j ≤ i then b ^ (2 : ℝ) else 0)) := rfl
        _ = ∑ i : Fin d, b ^ (2 : ℝ) * (∑ j, if j ≤ i then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          calc
            (∑ j, if j ≤ i then b ^ (2 : ℝ) else 0) = b ^ (2 : ℝ) * (∑ j, if j ≤ i then (1 : ℝ) else 0) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
            _ = b ^ (2 : ℝ) * (∑ j, if j ≤ i then (1 : ℝ) else 0) := rfl
        _ = ∑ i : Fin d, b ^ (2 : ℝ) * ((i.val : ℝ) + 1) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sum_ite_le i]
        _ = b ^ (2 : ℝ) * (∑ i : Fin d, ((i.val : ℝ) + 1)) := by
          rw [Finset.mul_sum]
        _ = b ^ (2 : ℝ) * ((d : ℝ) * ((d : ℝ) + 1) / 2) := by rw [sum_triangular d]
        _ = b ^ 2 * (d * (d + 1) / 2) := by
          simp [Real.rpow_two]
    -- Now take square roots
    have h_nonneg_frob : 0 ≤ ‖pgMat x‖ := norm_nonneg _
    have h_nonneg_rhs : 0 ≤ b * Real.sqrt (d * (d + 1) / 2) := by
      have h_sqrt_nonneg : 0 ≤ Real.sqrt (d * (d + 1) / 2) := Real.sqrt_nonneg _
      exact mul_nonneg hb_nonneg h_sqrt_nonneg
    have h_sq : ‖pgMat x‖ ^ 2 ≤ (b * Real.sqrt (d * (d + 1) / 2)) ^ 2 := by
      rw [h_frob_sq]
      have h_nonneg_arg : 0 ≤ (d : ℝ) * ((d : ℝ) + 1) / 2 := by
        have hd_nonneg : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
        nlinarith
      calc
        ∑ i, ∑ j, ‖pgMat x i j‖ ^ (2 : ℝ) ≤ b ^ 2 * (d * (d + 1) / 2) := h_sum_le
        _ = (b ^ 2) * ((Real.sqrt ((d : ℝ) * ((d : ℝ) + 1) / 2)) ^ 2) := by
          rw [Real.sq_sqrt h_nonneg_arg]
        _ = (b * Real.sqrt ((d : ℝ) * ((d : ℝ) + 1) / 2)) ^ 2 := by ring
    nlinarith
  -- Step 3: Combine
  calc
    ‖pgOp x‖ ≤ ‖pgMat x‖ := h_op_le_frob
    _ ≤ b * Real.sqrt (d * (d + 1) / 2) := h_frob_le

end AdversarialBco.Bit.Aux_tri_opNorm

namespace AdversarialBco.Bit.Aux_tri_gauge


open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.Frobenius
open AdversarialBco.Poly AdversarialBco.Bit

theorem _root_.AdversarialBco.Bit.tri_gauge {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (hKc : Convex ℝ K)
    (hB : Metric.closedBall 0 1 ⊆ K) : LipschitzWith 1 (gauge K) ∧ ∀ z, 0 ≤ gauge K z ∧ gauge K z ≤ ‖z‖ := by
  have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ K :=
    Metric.ball_subset_closedBall.trans hB
  have h_absorbent : Absorbent ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    (absorbent_ball_zero (by norm_num : (0 : ℝ) < 1)).mono Metric.ball_subset_closedBall
  have h_lipschitz : LipschitzWith 1 (gauge K) := by
    have := hKc.lipschitzWith_gauge (by norm_num : (0 : ℝ≥0) < 1) hball
    simpa using this
  refine ⟨h_lipschitz, fun z => ?_⟩
  have h_nonneg : 0 ≤ gauge K z := gauge_nonneg _
  have h_upper : gauge K z ≤ ‖z‖ := by
    calc
      gauge K z ≤ gauge (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) z :=
        gauge_mono h_absorbent hB z
      _ = ‖z‖ / (1 : ℝ) := gauge_closedBall (by norm_num) z
      _ = ‖z‖ := by norm_num
  exact ⟨h_nonneg, h_upper⟩

end AdversarialBco.Bit.Aux_tri_gauge

namespace AdversarialBco.Bit.Aux_tri_subgrad


open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.Frobenius
open AdversarialBco.Poly AdversarialBco.Bit

theorem _root_.AdversarialBco.Bit.tri_subgrad {d : ℕ} (r a b : ℝ) (ha : 0 < a) (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hu : ∀ z z', inner ℝ (u z) z' ≤ π z')
    (hu' : ∀ z, π z = inner ℝ (u z) z) (x x' : PgSp d) (hx : x ∈ triBox d r a b) (hx' : x' ∈ triBox d r a b)
    (y : EuclideanSpace ℝ (Fin d)) : triLoss π x y + inner ℝ (triV u x y) (x' - x) ≤ triLoss π x' y := by
  -- Extract box conditions from tri_box_iff
  have hx_tri := (tri_box_iff r a b x).mp hx
  have hx'_tri := (tri_box_iff r a b x').mp hx'
  rcases hx_tri with ⟨hμ, hL_lt, hdiag, habove⟩
  rcases hx'_tri with ⟨hμ', hL'_lt, hdiag', habove'⟩
  -- Set z = pgMu x + pgOp x y, z' = pgMu x' + pgOp x' y
  set z := pgMu x + pgOp x y with hz_def
  set z' := pgMu x' + pgOp x' y with hz'_def
  -- Unfold triLoss
  unfold triLoss
  -- Step 1: Gauge inequality π z' - π z ≥ A + B where
  --   A = ∑ i, (u z) i * ((pgMu x') i - (pgMu x) i)
  --   B = ∑ i, ∑ j, (if j ≤ i then (u z) i * y j else 0) * (pgMat x' i j - pgMat x i j)
  have h_gauge : π z' - π z ≥ (∑ i : Fin d, (u z) i * ((pgMu x') i - (pgMu x) i)) +
      (∑ i : Fin d, ∑ j : Fin d, (if j ≤ i then (u z) i * y j else 0) * (pgMat x' i j - pgMat x i j)) := by
    have h1 : π z' ≥ inner ℝ (u z) z' := hu z z'
    have h2 : π z = inner ℝ (u z) z := hu' z
    have h_diff : π z' - π z ≥ inner ℝ (u z) z' - inner ℝ (u z) z := by linarith
    have h_inner_sub : inner ℝ (u z) z' - inner ℝ (u z) z = inner ℝ (u z) (z' - z) := by
      rw [inner_sub_right]
    rw [h_inner_sub] at h_diff
    -- Now z' - z = (pgMu x' - pgMu x) + (pgOp x' y - pgOp x y)
    have h_zsub : z' - z = (pgMu x' - pgMu x) + (pgOp x' y - pgOp x y) := by
      dsimp [z, z']
      abel
    rw [h_zsub] at h_diff
    rw [inner_add_right] at h_diff
    -- Now we have two terms: inner ℝ (u z) (pgMu x' - pgMu x) + inner ℝ (u z) (pgOp x' y - pgOp x y)
    -- First term = ∑ i, (u z) i * ((pgMu x') i - (pgMu x) i)
    have h_first : inner ℝ (u z) (pgMu x' - pgMu x) = ∑ i : Fin d, (u z) i * ((pgMu x') i - (pgMu x) i) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [Pi.sub_apply, inner, mul_comm]
    -- Second term = ∑ i, ∑ j, (if j ≤ i then (u z) i * y j else 0) * (pgMat x' i j - pgMat x i j)
    have h_second : inner ℝ (u z) (pgOp x' y - pgOp x y) = ∑ i : Fin d, ∑ j : Fin d, (if j ≤ i then (u z) i * y j else 0) * (pgMat x' i j - pgMat x i j) := by
      -- pgOp x = Matrix.toEuclideanCLM (pgMat x), linear in the matrix
      have h_linear : pgOp x' y - pgOp x y = (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)) (pgMat x' - pgMat x) y := by
        calc
          pgOp x' y - pgOp x y = ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)) (pgMat x')) y - ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)) (pgMat x)) y := rfl
          _ = (((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)) (pgMat x')) - ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)) (pgMat x))) y := rfl
          _ = ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)) (pgMat x' - pgMat x)) y := by
            rw [map_sub (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d))]
      rw [h_linear]
      rw [Matrix.inner_toEuclideanCLM]
      -- Now: (u z).ofLp ⬝ᵥ (pgMat x' - pgMat x).mulVec y.ofLp
      -- Expand the dot product and matrix-vector multiplication
      rw [dotProduct]
      -- Now we have ∑ i, (u z).ofLp i * ((pgMat x' - pgMat x) *ᵥ y.ofLp) i
      -- Expand the matrix-vector multiplication
      have h_expand : ∀ i, ((pgMat x' - pgMat x) *ᵥ y.ofLp) i = ∑ j : Fin d, (pgMat x' i j - pgMat x i j) * y.ofLp j := by
        intro i
        simp [Matrix.mulVec_apply, Matrix.row_apply, dotProduct]
      simp_rw [h_expand]
      -- Now we have ∑ i, (u z).ofLp i * (∑ j, (pgMat x' i j - pgMat x i j) * y.ofLp j)
      have h_sum_eq : (∑ i : Fin d, ∑ j : Fin d, (u z) i * (pgMat x' i j - pgMat x i j) * y j) =
          (∑ i : Fin d, ∑ j : Fin d, (if j ≤ i then (u z) i * y j else 0) * (pgMat x' i j - pgMat x i j)) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases hji : j ≤ i
        · simp [hji, mul_comm, mul_left_comm, mul_assoc]
        · have h_lt : i < j := Fin.not_le.mp hji
          have hx_zero := hL_lt i j h_lt
          have hx'_zero := hL'_lt i j h_lt
          simp [hji, hx_zero, hx'_zero]
      simp_rw [Finset.mul_sum]
      -- Now we have ∑ i, ∑ j, (u z).ofLp i * ((pgMat x' i j - pgMat x i j) * y.ofLp j)
      -- Rewrite with associativity to match h_sum_eq
      have h_assoc : (∑ i : Fin d, ∑ j : Fin d, (u z).ofLp i * ((pgMat x' i j - pgMat x i j) * y.ofLp j)) =
          (∑ i : Fin d, ∑ j : Fin d, (u z).ofLp i * (pgMat x' i j - pgMat x i j) * y.ofLp j) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring
      rw [h_assoc]
      rw [h_sum_eq]
    -- Combine the two terms
    have h_sum : inner ℝ (u z) (pgMu x' - pgMu x) + inner ℝ (u z) (pgOp x' y - pgOp x y) =
        (∑ i : Fin d, (u z) i * ((pgMu x') i - (pgMu x) i)) +
        (∑ i : Fin d, ∑ j : Fin d, (if j ≤ i then (u z) i * y j else 0) * (pgMat x' i j - pgMat x i j)) := by
      rw [h_first, h_second]
    linarith
  -- Step 2: Inner product decomposition via pgSp_inner
  have h_inner : inner ℝ (triV u x y) (x' - x) = (∑ i : Fin d, (u z) i * ((pgMu x') i - (pgMu x) i)) +
      (∑ i : Fin d, ∑ j : Fin d, (if j ≤ i then (u z) i * y j else 0) * (pgMat x' i j - pgMat x i j)) -
      (pgKappa / d) * (∑ i : Fin d, (pgMat x' i i - pgMat x i i) / pgMat x i i) := by
    rw [pgSp_inner]
    -- Now: inner ℝ (pgMu (triV u x y)) (pgMu (x' - x)) + ∑ i, ∑ j, pgMat (triV u x y) i j * pgMat (x' - x) i j
    have h_mu : inner ℝ (pgMu (triV u x y)) (pgMu (x' - x)) = ∑ i : Fin d, (u z) i * ((pgMu x') i - (pgMu x) i) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp [triV, pgMu, z]
      simp [Pi.sub_apply, inner, mul_comm]
    have h_mat : (∑ i : Fin d, ∑ j : Fin d, pgMat (triV u x y) i j * pgMat (x' - x) i j) =
        (∑ i : Fin d, ∑ j : Fin d, (if j ≤ i then (u z) i * y j else 0) * (pgMat x' i j - pgMat x i j)) -
        (pgKappa / d) * (∑ i : Fin d, (pgMat x' i i - pgMat x i i) / pgMat x i i) := by
      dsimp [triV, pgMat, z]
      calc
        (∑ i : Fin d, ∑ j : Fin d, ((if j ≤ i then (u z) i * y j else 0) - (if i = j then pgKappa / d / pgMat x i i else 0)) * (pgMat x' i j - pgMat x i j))
            = (∑ i : Fin d, ∑ j : Fin d, ((if j ≤ i then (u z) i * y j else 0) * (pgMat x' i j - pgMat x i j) - (if i = j then pgKappa / d / pgMat x i i else 0) * (pgMat x' i j - pgMat x i j))) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          refine Finset.sum_congr rfl (fun j _ => ?_)
          ring
        _ = (∑ i : Fin d, ∑ j : Fin d, ((if j ≤ i then (u z) i * y j else 0) * (pgMat x' i j - pgMat x i j))) -
            (∑ i : Fin d, ∑ j : Fin d, ((if i = j then pgKappa / d / pgMat x i i else 0) * (pgMat x' i j - pgMat x i j))) := by
          simp_rw [Finset.sum_sub_distrib]
        _ = (∑ i : Fin d, ∑ j : Fin d, (if j ≤ i then (u z) i * y j else 0) * (pgMat x' i j - pgMat x i j)) -
            (∑ i : Fin d, (pgKappa / d / pgMat x i i) * (pgMat x' i i - pgMat x i i)) := by
          congr 1
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp_rw [ite_mul, zero_mul]
          simp [Finset.sum_ite_eq, Finset.mem_univ]
        _ = (∑ i : Fin d, ∑ j : Fin d, (if j ≤ i then (u z) i * y j else 0) * (pgMat x' i j - pgMat x i j)) -
            (pgKappa / d) * (∑ i : Fin d, (pgMat x' i i - pgMat x i i) / pgMat x i i) := by
          simp_rw [Finset.mul_sum]
          refine congrArg (fun t => _ - t) (Finset.sum_congr rfl (fun i _ => ?_))
          ring
    rw [h_mu, h_mat]
    ring
  -- Step 3: Log inequality using sp_neglog_subgrad
  have h_log : (pgKappa / d) * (∑ i : Fin d, Real.log (pgMat x i i) - ∑ i : Fin d, Real.log (pgMat x' i i)) ≥
      -(pgKappa / d) * (∑ i : Fin d, (pgMat x' i i - pgMat x i i) / pgMat x i i) := by
    have h_nonneg : 0 ≤ pgKappa / d := by
      have hpgKappa : 0 ≤ pgKappa := by
        unfold pgKappa
        norm_num
      have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
      exact div_nonneg hpgKappa hd
    have h_diag_pos : ∀ i : Fin d, 0 < pgMat x i i := by
      intro i
      have ha_le := hdiag i
      linarith
    have h_diag_pos' : ∀ i : Fin d, 0 < pgMat x' i i := by
      intro i
      have ha_le := hdiag' i
      linarith
    -- For each i, apply sp_neglog_subgrad
    have h_each (i : Fin d) : -Real.log (pgMat x i i) - (pgMat x' i i - pgMat x i i) / pgMat x i i ≤ -Real.log (pgMat x' i i) := by
      exact sp_neglog_subgrad (pgMat x i i) (pgMat x' i i) (h_diag_pos i) (h_diag_pos' i)
    -- Sum over i
    have h_sum : (∑ i : Fin d, (-Real.log (pgMat x i i) - (pgMat x' i i - pgMat x i i) / pgMat x i i)) ≤
        (∑ i : Fin d, -Real.log (pgMat x' i i)) := by
      exact Finset.sum_le_sum (fun i _ => h_each i)
    -- Rearrange the sums: ∑ i, -log L_ii = -(∑ i, log L_ii)
    rw [Finset.sum_sub_distrib] at h_sum
    rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib] at h_sum
    -- h_sum: -(∑ i, log (pgMat x i i)) - (∑ i, (pgMat x' i i - pgMat x i i) / pgMat x i i) ≤ -(∑ i, log (pgMat x' i i))
    -- Name the sums for clarity
    set A := ∑ i : Fin d, Real.log (pgMat x i i) with hA
    set B := ∑ i : Fin d, Real.log (pgMat x' i i) with hB
    set S2 := ∑ i : Fin d, (pgMat x' i i - pgMat x i i) / pgMat x i i with hS2
    -- Now h_sum: -A - S2 ≤ -B, i.e., -A - S2 ≤ -B
    -- Multiply by K = pgKappa / d ≥ 0
    have h_mul : (pgKappa / d) * (-A - S2) ≤ (pgKappa / d) * (-B) := by
      nlinarith
    -- Goal: K * (A - B) ≥ -K * S2
    -- From h_mul: K*(-A - S2) ≤ K*(-B) → -K*A - K*S2 ≤ -K*B → K*A + K*S2 ≥ K*B → K*(A-B) ≥ -K*S2
    nlinarith
  -- Step 4: Combine gauge, inner, and log inequalities
  linarith

end AdversarialBco.Bit.Aux_tri_subgrad

namespace AdversarialBco.Bit.Aux_tri_loss_meas


open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.Frobenius
open AdversarialBco.Poly AdversarialBco.Bit

theorem _root_.AdversarialBco.Bit.tri_loss_meas {d : ℕ} (π : EuclideanSpace ℝ (Fin d) → ℝ) (hπ : Continuous π) :
    Measurable (Function.uncurry (triLoss π)) := by
  have h_cont : Continuous (fun (p : PgSp d × EuclideanSpace ℝ (Fin d)) => pgMu p.1 + pgOp p.1 p.2) :=
    (pg_continuous d).2.2
  have h_first : Measurable (fun (p : PgSp d × EuclideanSpace ℝ (Fin d)) => π (pgMu p.1 + pgOp p.1 p.2)) :=
    (hπ.comp h_cont).measurable
  have h_second : Measurable (fun (p : PgSp d × EuclideanSpace ℝ (Fin d)) => pgKappa / d * ∑ i, Real.log (pgMat p.1 i i)) := by
    have h_each (i : Fin d) (hi : i ∈ Finset.univ) : Measurable (fun (p : PgSp d × EuclideanSpace ℝ (Fin d)) => Real.log (pgMat p.1 i i)) := by
      have h_meas_pgMat : Measurable (fun (p : PgSp d × EuclideanSpace ℝ (Fin d)) => pgMat p.1 i i) := by
        have : Continuous (fun (x : PgSp d) => x (Sum.inr (i, i))) :=
          PiLp.continuous_apply 2 (fun _ : Fin d ⊕ Fin d × Fin d => ℝ) (Sum.inr (i, i))
        have h : Measurable (fun (p : PgSp d × EuclideanSpace ℝ (Fin d)) => p.1 (Sum.inr (i, i))) :=
          (this.comp continuous_fst).measurable
        simpa [pgMat] using h
      exact Real.measurable_log.comp h_meas_pgMat
    have h_sum : Measurable (fun (p : PgSp d × EuclideanSpace ℝ (Fin d)) => ∑ i, Real.log (pgMat p.1 i i)) :=
      Finset.measurable_sum Finset.univ h_each
    exact (h_sum.const_mul (pgKappa / d))
  exact h_first.sub h_second

end AdversarialBco.Bit.Aux_tri_loss_meas

namespace AdversarialBco.Bit.Aux_tri_elo_le


open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.Frobenius
open AdversarialBco.Poly AdversarialBco.Bit

theorem _root_.AdversarialBco.Bit.tri_elo_le (d Lh : ℕ) (hd : 1 ≤ d) (hLh : 1 ≤ Lh) :
    pgKappa ^ 2 / (922 * (d : ℝ) ^ 2 * (7 / 5 * Lh) * (627 / 4000 * (2 ^ Lh - 1))) ≤ pgEh d (2 ^ Lh - 1) := by
  set ρ := (2 : ℝ) ^ Lh - 1 with hρ
  have hρpos : 0 < ρ := by
    have h2pow_nat : (2 : ℕ) ^ 1 ≤ (2 : ℕ) ^ Lh :=
      Nat.pow_le_pow_right (by norm_num) hLh
    have h2pow : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ Lh := by
      exact_mod_cast h2pow_nat
    have h2pow_one : (2 : ℝ) ^ (1 : ℕ) = (2 : ℝ) := by norm_num
    rw [h2pow_one] at h2pow
    linarith
  have h_one_plus_ρ : (1 : ℝ) + ρ = (2 : ℝ) ^ Lh := by
    dsimp [ρ]
    ring
  have h_log_one_plus_ρ : Real.log (1 + ρ) = (Lh : ℝ) * Real.log 2 := by
    rw [h_one_plus_ρ, Real.log_pow]
  have h_pgLam_sq : pgLam ρ ^ 2 = 2 * (Lh : ℝ) * Real.log 2 := by
    dsimp [pgLam]
    have h_nonneg : 0 ≤ 2 * Real.log (1 + ρ) := by
      have hlog : 0 ≤ Real.log (1 + ρ) := Real.log_nonneg (by
        have : 0 ≤ ρ := by linarith
        linarith
      )
      nlinarith
    rw [Real.sq_sqrt h_nonneg, h_log_one_plus_ρ]
    ring
  have h_pgLD : pgLD ρ = (627 / 4000 : ℝ) * ρ := by
    dsimp [pgLD, pgKappa, pgPB]
    ring
  have h_log_lt : Real.log 2 < 7/10 := by
    refine lt_of_lt_of_le Real.log_two_lt_d9 ?_
    norm_num
  have h_log_le : 2 * Real.log 2 ≤ 7/5 := by
    linarith
  have h_main : pgLam ρ ^ 2 * pgLD ρ ≤ (7/5 * (Lh : ℝ)) * ((627/4000 : ℝ) * ρ) := by
    rw [h_pgLam_sq, h_pgLD]
    have hLhpos : 0 < (Lh : ℝ) := by
      exact_mod_cast Nat.one_pos.trans_le hLh
    have h627pos : 0 < (627/4000 : ℝ) := by norm_num
    have hfactor_pos : 0 < (Lh : ℝ) * ((627/4000 : ℝ) * ρ) := by
      positivity
    nlinarith
  have h_pgKappa_sq_nonneg : 0 ≤ pgKappa ^ 2 := by
    dsimp [pgKappa]
    positivity
  have h_denom_pos : 0 < 922 * (d : ℝ) ^ 2 * pgLam ρ ^ 2 * pgLD ρ := by
    have h922pos : 0 < (922 : ℝ) := by norm_num
    have hdpos : 0 < (d : ℝ) := by exact_mod_cast Nat.one_pos.trans_le hd
    have hd2pos : 0 < (d : ℝ) ^ 2 := pow_pos hdpos 2
    have h_pgLam_pos : 0 < pgLam ρ := by
      dsimp [pgLam]
      have h_log_pos : 0 < Real.log (1 + ρ) := Real.log_pos (by linarith)
      have h_inner_pos : 0 < 2 * Real.log (1 + ρ) := by nlinarith
      exact Real.sqrt_pos.mpr h_inner_pos
    have h_pgLam_sq_pos : 0 < pgLam ρ ^ 2 := pow_pos h_pgLam_pos 2
    have h_pgLD_pos : 0 < pgLD ρ := by
      rw [h_pgLD]
      have h627pos : 0 < (627/4000 : ℝ) := by norm_num
      exact mul_pos h627pos hρpos
    refine mul_pos (mul_pos (mul_pos h922pos hd2pos) h_pgLam_sq_pos) h_pgLD_pos
  rw [pgEh, hρ]
  refine div_le_div_of_nonneg_left h_pgKappa_sq_nonneg h_denom_pos ?_
  have h922d2_nonneg : 0 ≤ 922 * (d : ℝ) ^ 2 := by positivity
  nlinarith

end AdversarialBco.Bit.Aux_tri_elo_le

