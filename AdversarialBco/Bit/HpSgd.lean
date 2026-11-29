/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Poly.PgLemmasProof
public import AdversarialBco.Poly.Df2AzumaProof

@[expose] public section

/-!
# The descent lemma: projected subgradient descent with high probability, the steps

The steps of the descent lemma, the coupled part of the position theorem; the lemma itself, with the slack of the
subgradient, is `hpSgdTau` (Unified/PosSgd.lean).

* `hp_condExp_freeze`: if `U` is `m`-measurable and `W` is independent of `m`, the conditional expectation of a bounded
  `g (U, W)` given `m` is `∫ g (U, w)` against the law of `W`.
* `hp_eps`: the Azuma deviation `ε = G Δ (2 N log(1/δ))^{1/2}` has `exp(-2 ε²/(N (2 G Δ)²)) = δ`.
* `hp_step`: one step, `l(x; y) - l(x°; y) ≤ ⟨Ṽ, x - x°⟩ + β Δ`.
-/


open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

universe u

/-- Freezing: if `U` is `m`-measurable and `W` is independent of `m`, the conditional expectation of a bounded
`g (U, W)` given `m` is `∫ g (U, w)` against the law of `W`. -/
theorem AdversarialBco.Bit.hp_condExp_freeze {Ω E Y : Type*} (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace E] [MeasurableSpace Y] (hm : m ≤ mΩ)
    (U : Ω → E) (hU : Measurable[m] U) (W : Ω → Y) (hW : Measurable W)
    (hind : Indep m (MeasurableSpace.comap W inferInstance) P) (g : E × Y → ℝ) (hg : Measurable g) (C : ℝ)
    (hgC : ∀ p, |g p| ≤ C) :
    P[fun ω => g (U ω, W ω) | m] =ᵐ[P] fun ω => ∫ w, g (U ω, w) ∂(P.map W) := by
  have hU' : Measurable U := hU.mono hm le_rfl
  have hint : Integrable (fun ω => g (U ω, W ω)) P :=
    Integrable.of_bound (hg.comp (hU'.prodMk hW)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hgC (U ω, W ω))
  set ν := P.map W with hν
  set h : E → ℝ := fun u => ∫ w, g (u, w) ∂ν with hh
  have hhm : Measurable h := (hg.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hhC : ∀ u, |h u| ≤ C := by
    intro u
    have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun w => g (u, w)) (C := C)
      (Filter.Eventually.of_forall fun w => by simpa [Real.norm_eq_abs] using hgC (u, w))
    simpa [Real.norm_eq_abs] using this
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hint ?_ ?_ ?_
  · intro s hs _
    exact (Integrable.of_bound ((hhm.comp hU').aestronglyMeasurable) C
      (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hhC (U ω))).integrableOn
  · intro s hs _
    have hs' : MeasurableSet s := hm s hs
    -- the pair `V = (U, 1_s)` is `m`-measurable, hence independent of `W`
    set V : Ω → E × ℝ := fun ω => (U ω, s.indicator (fun _ => (1 : ℝ)) ω) with hV
    have hVm : Measurable[m] V :=
      hU.prodMk ((measurable_const.indicator hs))
    have hV' : Measurable V := hVm.mono hm le_rfl
    have hVW : IndepFun V W P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_left hind hVm.comap_le
    have hmap := (indepFun_iff_map_prod_eq_prod_map_map hV'.aemeasurable hW.aemeasurable).1 hVW
    set k : (E × ℝ) × Y → ℝ := fun p => if p.1.2 = 1 then g (p.1.1, p.2) else 0 with hk
    have hkm : Measurable k := by
      refine Measurable.ite ?_ (hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        measurable_const
      exact (measurableSet_singleton (1 : ℝ)).preimage (measurable_snd.comp measurable_fst)
    have hkC : ∀ p, ‖k p‖ ≤ C := by
      intro p
      simp only [hk]
      split_ifs
      · simpa [Real.norm_eq_abs] using hgC _
      · simpa using (abs_nonneg _).trans (hgC (p.1.1, p.2))
    have hkint : Integrable k ((P.map V).prod ν) :=
      Integrable.of_bound hkm.aestronglyMeasurable C (Filter.Eventually.of_forall hkC)
    have hk1 : ∀ ω, k (V ω, W ω) = s.indicator (fun ω => g (U ω, W ω)) ω := by
      intro ω
      by_cases hω : ω ∈ s <;> simp [hk, hV, hω]
    have hk2 : ∀ ω, ∫ w, k (V ω, w) ∂ν = s.indicator (fun ω => h (U ω)) ω := by
      intro ω
      by_cases hω : ω ∈ s <;> simp [hk, hV, hω, hh]
    have e1 : ∫ ω in s, g (U ω, W ω) ∂P = ∫ ω, k (V ω, W ω) ∂P := by
      rw [← integral_indicator hs']
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω => (hk1 ω).symm)
    have e2 : ∫ ω in s, h (U ω) ∂P = ∫ ω, ∫ w, k (V ω, w) ∂ν ∂P := by
      rw [← integral_indicator hs']
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω => (hk2 ω).symm)
    rw [e1, e2]
    have f1 : ∫ ω, k (V ω, W ω) ∂P = ∫ p, k p ∂((P.map V).prod ν) := by
      rw [← hmap, integral_map (hV'.prodMk hW).aemeasurable hkm.aestronglyMeasurable]
    have f2 : ∫ ω, ∫ w, k (V ω, w) ∂ν ∂P = ∫ v, ∫ w, k (v, w) ∂ν ∂(P.map V) := by
      rw [integral_map hV'.aemeasurable]
      exact (hkm.stronglyMeasurable.integral_prod_right' (ν := ν)).aestronglyMeasurable
    rw [f1, f2, integral_prod _ hkint]
  · exact ((hhm.comp hU).stronglyMeasurable).aestronglyMeasurable

/-- The Azuma deviation at confidence `δ`: `exp(-2 ε²/(N (2 G Δ)²)) = δ` and `ε/N = G Δ (2 log(1/δ)/N)^{1/2}` at
`ε = G Δ (2 N log(1/δ))^{1/2}`. -/
theorem AdversarialBco.Bit.hp_eps (N G Δ δ : ℝ) (hN : 0 < N) (hG : 0 < G) (hΔ : 0 < Δ) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    Real.exp (-2 * (G * Δ * Real.sqrt (2 * N * Real.log (1 / δ))) ^ 2 / (N * (G * Δ - -(G * Δ)) ^ 2)) = δ ∧
      G * Δ * Real.sqrt (2 * N * Real.log (1 / δ)) / N = G * Δ * Real.sqrt (2 * Real.log (1 / δ) / N) := by
  have hl : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  constructor
  · rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : -2 * ((G * Δ) ^ 2 * (2 * N * Real.log (1 / δ))) / (N * (G * Δ - -(G * Δ)) ^ 2) =
        -Real.log (1 / δ) := by
      field_simp
      ring
    rw [this, Real.exp_neg, Real.exp_log (by positivity)]
    simp
  · rw [mul_div_assoc]
    congr 1
    rw [show 2 * Real.log (1 / δ) / N = (2 * N * Real.log (1 / δ)) / N ^ 2 by field_simp,
      Real.sqrt_div' _ (by positivity), Real.sqrt_sq hN.le]

/-- One step of the descent: by the subgradient inequality at `x` against `x°` and the rounding of the subgradient,
`l(x; w) - l(x°; w) ≤ ⟨Ṽ, x - x°⟩ + β Δ`. -/
theorem AdversarialBco.Bit.hp_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (lx lo β Δ : ℝ)
    (x xo Vx Vtx : E) (ha : lx + ⟪Vx, xo - x⟫ ≤ lo) (hc : ‖Vtx - Vx‖ ≤ β) (hd : ‖x - xo‖ ≤ Δ) :
    lx - lo ≤ ⟪Vtx, x - xo⟫ + β * Δ := by
  have h1 : ⟪Vx, xo - x⟫ = -⟪Vx, x - xo⟫ := by
    rw [← inner_neg_right, neg_sub]
  have h2 : ⟪Vx, x - xo⟫ = ⟪Vtx, x - xo⟫ - ⟪Vtx - Vx, x - xo⟫ := by
    rw [inner_sub_left]; ring
  have h3 : ⟪Vtx - Vx, x - xo⟫ ≥ -(β * Δ) := by
    have := abs_real_inner_le_norm (Vtx - Vx) (x - xo)
    have h4 : ‖Vtx - Vx‖ * ‖x - xo‖ ≤ β * Δ :=
      mul_le_mul hc hd (norm_nonneg _) ((norm_nonneg _).trans hc)
    linarith [neg_abs_le ⟪Vtx - Vx, x - xo⟫]
  linarith

