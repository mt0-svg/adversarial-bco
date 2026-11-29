/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Poly.Df2LawProof

@[expose] public section

/-!
# The world as a probability space

The world `ω = (gs, noise)` under `gaussStream.prod ν` (`WΩ`), with the sigma-field `gσ i` of term `i` of the Gaussian
stream.

* Generic lemmas: the gauge of a family of convex bodies containing `B̄(0, 1)` is measurable once membership is
  (`gauge_family_measurable`); independence on a product (`iIndep_prod_snd`); the exponential moments behind
  `E exp(e²) ≤ 2` for the noise of an instance (`gauss_exp_quarter`, `exp_sq_mid_le`); conditional expectations of a
  function of the second factor (`condExp_snd_le`, `condExp_snd_eq_zero`, from Lemma NZ on the product); the mean width
  of a ball (`pgMw_closedBall_le`, `inv_R_le_df2Mw`); an affine image of an interior point (`affine_interior_mem`).
* `indep_world`: the terms of the Gaussian stream at disjoint index sets, with the whole noise on one side, are
  independent (`iIndep_world`, from `iIndep_coords`).
* The marginals of the world and the integrability of the noise (`map_fst_world`, `map_snd_world`,
  `integrable_noise_world`, `integrable_noise_exp`, `integrable_noise_lin`).
-/

open MeasureTheory ProbabilityTheory
open AdversarialBco.RealRAM

namespace AdversarialBco.Poly

namespace Layer2

/-! ## Generic lemmas -/

open Pointwise in
theorem gauge_family_measurable {Θ : Type*} [MeasurableSpace Θ] {d : ℕ}
    (C : Θ → Set (EuclideanSpace ℝ (Fin d)))
    (hC : MeasurableSet {p : Θ × EuclideanSpace ℝ (Fin d) | p.2 ∈ C p.1})
    (hconv : ∀ q, Convex ℝ (C q)) (hball : ∀ q, Metric.closedBall 0 1 ⊆ C q) :
    Measurable fun p : Θ × EuclideanSpace ℝ (Fin d) => gauge (C p.1) p.2 := by
  have habs : ∀ q, Absorbent ℝ (C q) := fun q =>
    absorbent_nhds_zero (Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 one_pos) (hball q))
  have h0 : ∀ q, (0 : EuclideanSpace ℝ (Fin d)) ∈ C q := fun q =>
    hball q (Metric.mem_closedBall_self zero_le_one)
  have key : ∀ t : ℝ, (fun p : Θ × EuclideanSpace ℝ (Fin d) => gauge (C p.1) p.2) ⁻¹' Set.Iio t =
      ⋃ r ∈ {r : ℚ | 0 < r ∧ (r : ℝ) < t},
        (fun p : Θ × EuclideanSpace ℝ (Fin d) => (p.1, (r : ℝ)⁻¹ • p.2)) ⁻¹' {p | p.2 ∈ C p.1} := by
    intro t
    ext ⟨q, x⟩
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro h
      obtain ⟨b, hb0, hbt, hxb⟩ := exists_lt_of_gauge_lt (habs q) h
      obtain ⟨r, hbr, hrt⟩ := exists_rat_btwn hbt
      have hr0 : (0 : ℝ) < r := hb0.trans hbr
      refine ⟨r, ⟨by exact_mod_cast hr0, hrt⟩, ?_⟩
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ hb0.ne'] at hxb
      have e : (r : ℝ)⁻¹ • x = (b / r) • (b⁻¹ • x) := by
        rw [smul_smul]; congr 1; field_simp
      rw [e]
      exact (hconv q).smul_mem_of_zero_mem (h0 q) hxb ⟨by positivity, (div_le_one hr0).mpr hbr.le⟩
    · rintro ⟨r, ⟨hr0, hrt⟩, hx⟩
      have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
      have hx' : x ∈ (r : ℝ) • C q := (Set.mem_smul_set_iff_inv_smul_mem₀ hr0'.ne' _ _).mpr hx
      exact (gauge_le_of_mem hr0'.le hx').trans_lt hrt
  refine measurable_of_Iio fun t => ?_
  rw [key t]
  refine MeasurableSet.biUnion (Set.to_countable _) fun r _ => ?_
  exact hC.preimage (measurable_fst.prodMk (by fun_prop))

theorem gauss_exp_quarter :
    Integrable (fun x : ℝ => Real.exp ((x / 2) ^ 2)) (gaussianReal 0 1) ∧
      ∫ x, Real.exp ((x / 2) ^ 2) ∂(gaussianReal 0 1) ≤ 2 := by
  have hv : (1 : NNReal) ≠ 0 := by norm_num
  have hb : (0 : ℝ) < 1/4 := by norm_num
  have h2pos : Real.sqrt 2 > 0 := Real.sqrt_pos.mpr (by norm_num : 0 < (2 : ℝ))
  have hπpos : Real.sqrt Real.pi > 0 := Real.sqrt_pos.mpr (by positivity : 0 < Real.pi)
  have hpdf_eq : gaussianPDFReal 0 1 = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
    ext x
    simp [gaussianPDFReal_def]
  have h_exp_prod (x : ℝ) : Real.exp (-x ^ 2 / 2) * Real.exp ((x / 2) ^ 2) = Real.exp (-(1/4 : ℝ) * x ^ 2) := by
    calc
      Real.exp (-x ^ 2 / 2) * Real.exp ((x / 2) ^ 2) = Real.exp ((-x ^ 2 / 2) + ((x / 2) ^ 2)) := by
        rw [Real.exp_add]
      _ = Real.exp (-(1/4 : ℝ) * x ^ 2) := by ring_nf
  constructor
  · -- integrability
    rw [gaussianReal_of_var_ne_zero 0 hv]
    rw [integrable_withDensity_iff (measurable_gaussianPDF 0 1) ?_]
    · -- integrability of the product with density
      have h_int : Integrable (fun x : ℝ => Real.exp (-(1/4 : ℝ) * x ^ 2)) volume :=
        integrable_exp_neg_mul_sq hb
      have h_eq : (fun x : ℝ => Real.exp ((x / 2) ^ 2) * (gaussianPDF 0 1 x).toReal) =
                 (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1/4 : ℝ) * x ^ 2)) := by
        ext x
        have hpos : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by positivity
        calc
          Real.exp ((x / 2) ^ 2) * (gaussianPDF 0 1 x).toReal
              = Real.exp ((x / 2) ^ 2) * (ENNReal.ofReal (gaussianPDFReal 0 1 x)).toReal := by rfl
          _ = Real.exp ((x / 2) ^ 2) * (ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))).toReal := by rw [hpdf_eq]
          _ = Real.exp ((x / 2) ^ 2) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) := by
            rw [ENNReal.toReal_ofReal hpos]
          _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-x ^ 2 / 2) * Real.exp ((x / 2) ^ 2)) := by
            simp [mul_comm, mul_left_comm, mul_assoc]
          _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1/4 : ℝ) * x ^ 2) := by rw [h_exp_prod x]
      rw [h_eq]
      exact h_int.const_mul ((Real.sqrt (2 * Real.pi))⁻¹)
    · -- finite almost everywhere
      refine Filter.Eventually.of_forall fun x => ?_
      simp [gaussianPDF]
  · -- integral inequality
    calc
      ∫ x, Real.exp ((x / 2) ^ 2) ∂(gaussianReal 0 1)
          = ∫ x, gaussianPDFReal 0 1 x • Real.exp ((x / 2) ^ 2) := by
        rw [integral_gaussianReal_eq_integral_smul hv]
      _ = ∫ x, (gaussianPDFReal 0 1 x * Real.exp ((x / 2) ^ 2)) := by
        refine integral_congr_ae ?_
        filter_upwards with x
        simp [smul_eq_mul]
      _ = ∫ x, ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) * Real.exp ((x / 2) ^ 2) := by
        simp [hpdf_eq]
      _ = ∫ x, (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-x ^ 2 / 2) * Real.exp ((x / 2) ^ 2)) := by
        refine integral_congr_ae ?_
        filter_upwards with x
        ring
      _ = ∫ x, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1/4 : ℝ) * x ^ 2) := by
        simp [h_exp_prod]
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x, Real.exp (-(1/4 : ℝ) * x ^ 2) := by
        rw [MeasureTheory.integral_const_mul]
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / (1/4 : ℝ)) := by rw [integral_gaussian]
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (4 * Real.pi) := by ring_nf
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt 4 * Real.sqrt Real.pi) := by
        rw [Real.sqrt_mul (show 0 ≤ (4 : ℝ) from by norm_num) Real.pi]
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.sqrt Real.pi) := by norm_num
      _ = Real.sqrt 2 := by
        field_simp [ne_of_gt h2pos, ne_of_gt hπpos]
        calc
          2 * Real.sqrt Real.pi = Real.sqrt 4 * Real.sqrt Real.pi := by norm_num
          _ = Real.sqrt (4 * Real.pi) := by rw [← Real.sqrt_mul (show 0 ≤ (4 : ℝ) from by norm_num) Real.pi]
          _ = Real.sqrt (2 * (2 * Real.pi)) := by ring_nf
          _ = Real.sqrt 2 * Real.sqrt (2 * Real.pi) := by
            rw [Real.sqrt_mul (show 0 ≤ (2 : ℝ) from by norm_num) (2 * Real.pi)]
          _ = Real.sqrt (2 * Real.pi) * Real.sqrt 2 := by ring
      _ ≤ 2 := by
        have h : Real.sqrt 2 ≤ 2 := by
          have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
          nlinarith
        exact h

theorem exp_sq_mid_le (a c : ℝ) :
    Real.exp (((a + c) / 2) ^ 2) ≤ (Real.exp (a ^ 2) + Real.exp (c ^ 2)) / 2 := by
  have h_sq_ineq : ((a + c) / 2) ^ 2 ≤ (a ^ 2 + c ^ 2) / 2 := by
    have h : (a - c) ^ 2 ≥ 0 := sq_nonneg (a - c)
    nlinarith
  have h_exp_ineq : Real.exp (((a + c) / 2) ^ 2) ≤ Real.exp ((a ^ 2 + c ^ 2) / 2) := by
    rwa [Real.exp_le_exp]
  have h_exp_add : Real.exp ((a ^ 2 + c ^ 2) / 2) = Real.exp (a ^ 2 / 2) * Real.exp (c ^ 2 / 2) := by
    calc
      Real.exp ((a ^ 2 + c ^ 2) / 2) = Real.exp (a ^ 2 / 2 + c ^ 2 / 2) := by ring
      _ = Real.exp (a ^ 2 / 2) * Real.exp (c ^ 2 / 2) := by rw [Real.exp_add]
  have h_mul_ineq : Real.exp (a ^ 2 / 2) * Real.exp (c ^ 2 / 2) ≤
      ((Real.exp (a ^ 2 / 2)) ^ 2 + (Real.exp (c ^ 2 / 2)) ^ 2) / 2 := by
    have h := two_mul_le_add_sq (Real.exp (a ^ 2 / 2)) (Real.exp (c ^ 2 / 2))
    linarith
  have h_sq_exp_a : (Real.exp (a ^ 2 / 2)) ^ 2 = Real.exp (a ^ 2) := by
    calc
      (Real.exp (a ^ 2 / 2)) ^ 2 = Real.exp (a ^ 2 / 2) * Real.exp (a ^ 2 / 2) := by ring
      _ = Real.exp (a ^ 2 / 2 + a ^ 2 / 2) := by rw [Real.exp_add]
      _ = Real.exp (a ^ 2) := by ring
  have h_sq_exp_c : (Real.exp (c ^ 2 / 2)) ^ 2 = Real.exp (c ^ 2) := by
    calc
      (Real.exp (c ^ 2 / 2)) ^ 2 = Real.exp (c ^ 2 / 2) * Real.exp (c ^ 2 / 2) := by ring
      _ = Real.exp (c ^ 2 / 2 + c ^ 2 / 2) := by rw [Real.exp_add]
      _ = Real.exp (c ^ 2) := by ring
  calc
    Real.exp (((a + c) / 2) ^ 2) ≤ Real.exp ((a ^ 2 + c ^ 2) / 2) := h_exp_ineq
    _ = Real.exp (a ^ 2 / 2) * Real.exp (c ^ 2 / 2) := h_exp_add
    _ ≤ ((Real.exp (a ^ 2 / 2)) ^ 2 + (Real.exp (c ^ 2 / 2)) ^ 2) / 2 := h_mul_ineq
    _ = (Real.exp (a ^ 2) + Real.exp (c ^ 2)) / 2 := by rw [h_sq_exp_a, h_sq_exp_c]

theorem pgMw_closedBall_le {d : ℕ} (R : ℝ) (hR : 0 < R) :
    pgMw (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) ≤ 1 / R := by
  unfold pgMw
  have hg : (fun g : EuclideanSpace ℝ (Fin d) =>
    gauge (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) g) =
    (fun g => ‖g‖ / R) := by
    ext g
    exact gauge_closedBall (hR.le) g
  rw [hg]
  rw [MeasureTheory.integral_div]
  by_cases hI : (∫ g, ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) = 0
  · rw [hI]
    simp
    exact hR.le
  · have h_eq : ((∫ g, ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) / R) /
      (∫ g, ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) = 1 / R := by
      field_simp [hI]
    rw [h_eq]

theorem inv_R_le_df2Mw (d : ℕ) (hd : 1 ≤ d) :
    1 / (134 * d * Real.sqrt (Real.log (2 * d + 2))) ≤ df2Mw d := by
  have hdpos_nat : 0 < d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos_nat
  have hd_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  -- log(2d+2) ≥ 1
  have hlog_one : (1 : ℝ) ≤ Real.log (2 * (d : ℝ) + 2) := by
    have h4le : (4 : ℝ) ≤ 2 * (d : ℝ) + 2 := by nlinarith
    have h4pos : (0 : ℝ) < (4 : ℝ) := by norm_num
    have hlog4 : Real.log (4 : ℝ) ≤ Real.log (2 * (d : ℝ) + 2) :=
      Real.log_le_log h4pos h4le
    have h_one_le_log4 : (1 : ℝ) ≤ Real.log (4 : ℝ) := by
      have h_exp_lt : Real.exp (1 : ℝ) < (4 : ℝ) := by
        have h := Real.exp_one_lt_d9
        linarith
      have hpos_exp : (0 : ℝ) < Real.exp (1 : ℝ) := Real.exp_pos (1 : ℝ)
      have h := Real.log_lt_log hpos_exp h_exp_lt
      have h' : (1 : ℝ) < Real.log (4 : ℝ) := by
        simpa [Real.log_exp (1 : ℝ)] using h
      exact le_of_lt h'
    linarith
  -- sqrt(log(2d+2)) ≥ 1
  have hsqrt_log_one : (1 : ℝ) ≤ Real.sqrt (Real.log (2 * (d : ℝ) + 2)) := by
    calc
      (1 : ℝ) = Real.sqrt (1 : ℝ) := by norm_num
      _ ≤ Real.sqrt (Real.log (2 * (d : ℝ) + 2)) := Real.sqrt_le_sqrt hlog_one
  -- sqrt(d+1) ≥ 1
  have h_sqrt_d_ge_one : (1 : ℝ) ≤ Real.sqrt ((d : ℝ) + 1) := by
    calc
      (1 : ℝ) = Real.sqrt (1 : ℝ) := by norm_num
      _ ≤ Real.sqrt ((d : ℝ) + 1) := Real.sqrt_le_sqrt (by nlinarith)
  -- key inequality: 1/134 ≤ 1.27 * sqrt(d+1)
  have h_one_div_134_le : (1 : ℝ) / 134 ≤ 1.27 * Real.sqrt ((d : ℝ) + 1) := by
    have h_ineq : (1 : ℝ) / 134 ≤ 1.27 * Real.sqrt (2 : ℝ) := by
      have h_sqrt2_ge_one : (1 : ℝ) ≤ Real.sqrt (2 : ℝ) := by
        calc
          (1 : ℝ) = Real.sqrt (1 : ℝ) := by norm_num
          _ ≤ Real.sqrt (2 : ℝ) := Real.sqrt_le_sqrt (by norm_num)
      nlinarith
    calc
      (1 : ℝ) / 134 ≤ 1.27 * Real.sqrt (2 : ℝ) := h_ineq
      _ ≤ 1.27 * Real.sqrt ((d : ℝ) + 1) := by
        have h_sqrt2_le : Real.sqrt (2 : ℝ) ≤ Real.sqrt ((d : ℝ) + 1) :=
          Real.sqrt_le_sqrt (by nlinarith)
        nlinarith
  -- combine
  have h_left : 1 / (134 * (d : ℝ) * Real.sqrt (Real.log (2 * (d : ℝ) + 2))) ≤
      1 / (134 * (d : ℝ)) := by
    refine (one_div_le_one_div ?_ ?_).mpr ?_
    · positivity
    · positivity
    · nlinarith
  have h_right : 1 / (134 * (d : ℝ)) ≤ df2Mw d := by
    unfold df2Mw
    calc
      1 / (134 * (d : ℝ)) = (1 / 134) / (d : ℝ) := by ring
      _ ≤ (1.27 * Real.sqrt ((d : ℝ) + 1)) / (d : ℝ) :=
        div_le_div_of_nonneg_right h_one_div_134_le (by positivity)
      _ = 1.27 * Real.sqrt ((d : ℝ) + 1) / (d : ℝ) := by ring
  linarith

theorem affine_interior_mem {d : ℕ} (K C : Set (EuclideanSpace ℝ (Fin d)))
    (μ : EuclideanSpace ℝ (Fin d)) (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hA : Function.Surjective A) (hC : ∀ y ∈ C, μ + A y ∈ K) (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ interior C) :
    μ + A y ∈ interior K := by
  have h_open_A : IsOpenMap A := ContinuousLinearMap.isOpenMap A hA
  have h_open_trans : IsOpenMap (fun (z : EuclideanSpace ℝ (Fin d)) => μ + z) := by
    have : IsOpenMap (Homeomorph.addLeft μ) := (Homeomorph.addLeft μ).isOpenMap
    simpa [Homeomorph.coe_addLeft] using this
  have h_open_h : IsOpenMap (fun (z : EuclideanSpace ℝ (Fin d)) => μ + A z) :=
    h_open_trans.comp h_open_A
  have h_int_open : IsOpen (interior C) := isOpen_interior
  have h_int_sub_C : interior C ⊆ C := interior_subset
  set h := fun (z : EuclideanSpace ℝ (Fin d)) => μ + A z with hh
  have h_img_open : IsOpen (h '' interior C) :=
    h_open_h (interior C) h_int_open
  have h_img_sub_K : h '' interior C ⊆ K := by
    rintro z ⟨w, hw, rfl⟩
    exact hC w (h_int_sub_C hw)
  have h_img_sub_int_K : h '' interior C ⊆ interior K :=
    interior_maximal h_img_sub_K h_img_open
  have hy_mem : h y ∈ h '' interior C := by
    refine ⟨y, hy, ?_⟩
    rfl
  exact h_img_sub_int_K hy_mem

/-! ## The world as a probability space -/

/-- The sample space of the world: the Gaussian stream and the noise. -/
abbrev WΩ : Type := (ℕ → ℝ) × (ℕ → ℝ)

instance isProb_gaussStream : IsProbabilityMeasure gaussStream := by
  unfold gaussStream; infer_instance

theorem measurable_pi_of {Ω ι : Type*} {m : MeasurableSpace Ω} {g : Ω → ι → ℝ} (h : ∀ i, Measurable[m] fun x => g x i) :
    Measurable[m] g :=
  measurable_pi_iff.mpr h

variable {d : ℕ}

end Layer2

end AdversarialBco.Poly
