/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Poly.Df2EvTools
public import AdversarialBco.Poly.Df2Layer2
public import AdversarialBco.Poly.GaussConcProof
public import AdversarialBco.Poly.PgLemmasProof
public import AdversarialBco.Poly.SrcToolsProof

@[expose] public section

/-!
# The leaves of the budget of Noise, Pi and Gauss

Self-contained facts for the budget of the events Noise, Pi and Gauss: the extension is `extOf` at `c = 2/ε`,
nonnegative, of linear growth and continuous; the surrogate of a convex function of linear growth is convex; the tail
of the gauge of a Gaussian point of small spread (lem:ons:mink, then the Lipschitz concentration at the constant
`1/2`); the tails of the noise and of the draw in one round; the facts of the parameters `df2oPar` the budget reads.
-/

open MeasureTheory ProbabilityTheory
open Matrix
open scoped Matrix ENNReal NNReal Topology

namespace AdversarialBco.Poly.EvGY

variable {d : ℕ}

/-! ## The extension -/

theorem df2Pip_eq (p : Df2OPar) (Kt : Set (EuclideanSpace ℝ (Fin d))) : df2Pip p Kt = pipOf Kt p.eps := rfl

theorem df2Ext_eq (p : Df2OPar) (Kt : Set (EuclideanSpace ℝ (Fin d))) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    df2Ext p Kt g = extOf Kt p.eps (2 / p.eps) g := by
  funext x
  simp only [df2Ext, extOf, df2Pip_eq]
  ring

/-- `0 ≤ e(x) ≤ (1 + c) (1 + |x|/(1 - ε))`. -/
theorem extOf_abs_le (K : Set (EuclideanSpace ℝ (Fin d))) (hK : Convex ℝ K) (hKc : IsClosed K)
    (hball : Metric.closedBall 0 1 ⊆ K) (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf01 : ∀ x ∈ K, f x ∈ Set.Icc 0 1)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (c : ℝ) (hc : 0 ≤ c) (x : EuclideanSpace ℝ (Fin d)) :
    |extOf K ε c f x| ≤ (1 + c) + (1 + c) / (1 - ε) * ‖x‖ := by
  set p := pipOf K ε x with hp
  have hp_ge_one : 1 ≤ p := by
    dsimp [p, pipOf]
    exact le_max_left _ _
  have hp_pos : 0 < p := by linarith
  set y := p⁻¹ • x with hy
  have hy_mem_K : y ∈ K := by
    have h1 : (1 - ε)⁻¹ • y ∈ K := by
      dsimp [y]
      exact pip_play_mem K hK hKc hball ε hε0 hε1 x
    have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ K := by
      have mem_closedBall : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [Metric.mem_closedBall, dist_self]
        exact zero_le_one
      exact hball mem_closedBall
    have h_smul_mem : (1 - ε) • ((1 - ε)⁻¹ • y) ∈ K := by
      apply hK.smul_mem_of_zero_mem h0 h1
      constructor
      · linarith
      · linarith
    have hy_eq : y = (1 - ε) • ((1 - ε)⁻¹ • y) := by
      dsimp [y]
      calc
        p⁻¹ • x = (1 : ℝ) • (p⁻¹ • x) := by simp
        _ = ((1 - ε) * (1 - ε)⁻¹) • (p⁻¹ • x) := by
          field_simp [show 1 - ε ≠ 0 from by linarith]
        _ = (1 - ε) • ((1 - ε)⁻¹ • (p⁻¹ • x)) := by simp [smul_smul, mul_assoc]
        _ = (1 - ε) • ((1 - ε)⁻¹ • y) := rfl
    rw [hy_eq]
    exact h_smul_mem
  have fy_range : f y ∈ Set.Icc (0 : ℝ) 1 := hf01 y hy_mem_K
  rcases fy_range with ⟨fy_nonneg, fy_le_one⟩
  have h_val_nonneg : 0 ≤ p * f y + c * (p - 1) := by
    nlinarith
  have h_val_eq_abs : |p * f y + c * (p - 1)| = p * f y + c * (p - 1) := by
    rw [abs_of_nonneg h_val_nonneg]
  have h_val_le : p * f y + c * (p - 1) ≤ (1 + c) * p := by
    nlinarith
  have h_gauge_le_norm : gauge K x ≤ ‖x‖ := by
    have hball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ K := by
      intro z hz
      apply hball
      rw [Metric.mem_closedBall]
      have hdist := Metric.mem_ball.mp hz
      linarith
    have := mul_gauge_le_norm (x := x) hball_sub
    simpa [one_mul] using this
  have hp_le : p ≤ 1 + ‖x‖ / (1 - ε) := by
    dsimp [p, pipOf]
    have h_gauge_div : gauge K x / (1 - ε) ≤ ‖x‖ / (1 - ε) := by
      apply div_le_div_of_nonneg_right h_gauge_le_norm
      linarith
    have h_one_le : (1 : ℝ) ≤ 1 + ‖x‖ / (1 - ε) := by
      have h_nonneg : 0 ≤ ‖x‖ / (1 - ε) := by
        apply div_nonneg (norm_nonneg _) (by linarith)
      linarith
    have h_gauge_div_le : gauge K x / (1 - ε) ≤ 1 + ‖x‖ / (1 - ε) := by
      linarith
    exact max_le h_one_le h_gauge_div_le
  have h_bound : (1 + c) * p ≤ (1 + c) + (1 + c) / (1 - ε) * ‖x‖ := by
    have h_mul : (1 + c) * p ≤ (1 + c) * (1 + ‖x‖ / (1 - ε)) := by
      nlinarith
    have h_eq : (1 + c) * (1 + ‖x‖ / (1 - ε)) = (1 + c) + (1 + c) / (1 - ε) * ‖x‖ := by
      field_simp [show 1 - ε ≠ 0 from by linarith]
    linarith
  dsimp [extOf, p]
  calc
    |p * f ((p⁻¹) • x) + c * (p - 1)| = p * f ((p⁻¹) • x) + c * (p - 1) := h_val_eq_abs
    _ ≤ (1 + c) * p := h_val_le
    _ ≤ (1 + c) + (1 + c) / (1 - ε) * ‖x‖ := h_bound

/-- A convex function on a finite-dimensional space is continuous. -/
theorem continuous_of_convexOn_univ (F : EuclideanSpace ℝ (Fin d) → ℝ) (hF : ConvexOn ℝ Set.univ F) :
    Continuous F := by
  have h := ConvexOn.continuousOn isOpen_univ hF
  rwa [continuousOn_univ] at h

/-! ## The surrogate -/

/-- The surrogate of a convex continuous function of linear growth is convex for `λ > 0`. -/
theorem df2Surr_convex (e : EuclideanSpace ℝ (Fin d) → ℝ) (he : ConvexOn ℝ Set.univ e) (hec : Continuous e)
    (a b : ℝ) (hg : ∀ x, |e x| ≤ a + b * ‖x‖) (μ : EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (lam : ℝ) (hlam : 0 < lam) :
    ConvexOn ℝ Set.univ (df2Surr e μ A lam) := by
  let γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have h_one_div_lam_pos : 0 < 1 / lam := div_pos (by norm_num) hlam
  have h_one_div_lam_nonneg : 0 ≤ 1 / lam := le_of_lt h_one_div_lam_pos
  -- Replace b with |b| to avoid sign issues; note that |e x| ≤ a + b * ‖x‖ ≤ a + |b| * ‖x‖
  have h_bound' : ∀ x, |e x| ≤ a + |b| * ‖x‖ := by
    intro x
    apply le_trans (hg x)
    have h_le : b * ‖x‖ ≤ |b| * ‖x‖ := by
      gcongr
      exact le_abs_self b
    nlinarith
  have h_int_norm : Integrable (fun (g : EuclideanSpace ℝ (Fin d)) => ‖g‖) γ := by
    have h_memLp : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 γ :=
      IsGaussian.memLp_two_id
    have h_int_norm_sq : Integrable (fun g => ‖g‖ ^ 2) γ := by
      have := h_memLp.integrable_norm_rpow' (p := 2)
      simpa using this
    have h_bound : ∀ g : EuclideanSpace ℝ (Fin d), ‖g‖ ≤ 1 + ‖g‖ ^ 2 := by
      intro g
      have h_sq : (‖g‖ - 1/2) ^ 2 ≥ 0 := pow_two_nonneg _
      nlinarith
    refine Integrable.mono' (integrable_const (1 : ℝ) |>.add h_int_norm_sq) ?_ ?_
    · have h_cont : Continuous (fun g : EuclideanSpace ℝ (Fin d) => ‖g‖) := by continuity
      exact h_cont.aestronglyMeasurable
    · filter_upwards with g
      simpa using h_bound g
  have h_int_e_comp (w : EuclideanSpace ℝ (Fin d)) :
      Integrable (fun g => e ((1 - lam) • (μ + A g) + lam • w)) γ := by
    have h_bound : ∀ g, |e ((1 - lam) • (μ + A g) + lam • w)| ≤
        a + |b| * (|1 - lam| * (‖μ‖ + ‖A‖ * ‖g‖) + |lam| * ‖w‖) := by
      intro g
      apply le_trans (h_bound' _)
      have h_norm : ‖(1 - lam) • (μ + A g) + lam • w‖ ≤
          |1 - lam| * (‖μ‖ + ‖A‖ * ‖g‖) + |lam| * ‖w‖ := by
        calc
          ‖(1 - lam) • (μ + A g) + lam • w‖
              ≤ ‖(1 - lam) • (μ + A g)‖ + ‖lam • w‖ := norm_add_le _ _
          _ = |1 - lam| * ‖μ + A g‖ + |lam| * ‖w‖ := by
            simp [← smul_add, norm_smul, Real.norm_eq_abs]
          _ ≤ |1 - lam| * (‖μ‖ + ‖A g‖) + |lam| * ‖w‖ := by
            gcongr
            exact norm_add_le _ _
          _ ≤ |1 - lam| * (‖μ‖ + ‖A‖ * ‖g‖) + |lam| * ‖w‖ := by
            gcongr
            exact A.le_opNorm g
      have h_nonneg_abs_b : 0 ≤ |b| := abs_nonneg _
      have h_mul : |b| * ‖(1 - lam) • (μ + A g) + lam • w‖ ≤
          |b| * (|1 - lam| * (‖μ‖ + ‖A‖ * ‖g‖) + |lam| * ‖w‖) := by
        gcongr
      nlinarith
    have h_int_rhs : Integrable (fun g => a + |b| * (|1 - lam| * (‖μ‖ + ‖A‖ * ‖g‖) + |lam| * ‖w‖)) γ := by
      have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) => a) γ := integrable_const _
      have h2 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) => |b| * |1 - lam| * ‖μ‖) γ := integrable_const _
      have h3 : Integrable (fun g : EuclideanSpace ℝ (Fin d) => (|b| * |1 - lam| * ‖A‖) * ‖g‖) γ := by
        -- Use Integrable.const_mul or similar
        convert h_int_norm.smul (|b| * |1 - lam| * ‖A‖) using 1
      have h4 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) => |b| * |lam| * ‖w‖) γ := integrable_const _
      have h_rhs_eq : (fun g : EuclideanSpace ℝ (Fin d) => a + |b| * (|1 - lam| * (‖μ‖ + ‖A‖ * ‖g‖) + |lam| * ‖w‖)) =
          fun g => a + |b| * |1 - lam| * ‖μ‖ + (|b| * |1 - lam| * ‖A‖) * ‖g‖ + |b| * |lam| * ‖w‖ := by
        ext g; ring
      rw [h_rhs_eq]
      exact ((h1.add h2).add h3).add h4
    refine Integrable.mono' h_int_rhs ?_ ?_
    · have h_cont : Continuous (fun g => (1 - lam) • (μ + A g) + lam • w) := by
        refine Continuous.add ?_ ?_
        · -- (1 - lam) • (μ + A g)
          have h_add : Continuous (fun g : EuclideanSpace ℝ (Fin d) => μ + A g) := by
            refine Continuous.add continuous_const A.continuous
          have h_smul : Continuous (fun g : EuclideanSpace ℝ (Fin d) => (1 - lam) • (μ + A g)) :=
            (continuous_const (y := (1 - lam))).smul h_add
          simpa [smul_add] using h_smul
        · -- lam • w
          exact continuous_const
      exact (hec.comp h_cont).aestronglyMeasurable
    · filter_upwards with g
      simpa [Real.norm_eq_abs] using h_bound g
  let C := ∫ g, e (μ + A g) ∂γ
  let I : EuclideanSpace ℝ (Fin d) → ℝ := fun z =>
    ∫ g, e ((1 - lam) • (μ + A g) + lam • z) ∂γ
  have h_df2Surr_eq : df2Surr e μ A lam = fun z => (1 - 1 / lam) * C + (1 / lam) * I z := by
    ext z
    dsimp [df2Surr, C, I]
  rw [h_df2Surr_eq]
  have h_const_convex : ConvexOn ℝ Set.univ (fun _ : EuclideanSpace ℝ (Fin d) => (1 - 1 / lam) * C) :=
    convexOn_const _ convex_univ
  have h_I_convex : ConvexOn ℝ Set.univ I := by
    refine integral_convexOn_of_integrand_ae convex_univ (Filter.Eventually.of_forall fun g => ?_)
      fun w _ => h_int_e_comp w
    refine ⟨convex_univ, fun x _ y _ p q hp hq hpq => ?_⟩
    have hc : (1 - lam) • (μ + A g) = (p + q) • ((1 - lam) • (μ + A g)) := by rw [hpq, one_smul]
    have key : (1 - lam) • (μ + A g) + lam • (p • x + q • y) =
        p • ((1 - lam) • (μ + A g) + lam • x) + q • ((1 - lam) • (μ + A g) + lam • y) := by
      conv_lhs => rw [hc]
      module
    calc e ((1 - lam) • (μ + A g) + lam • (p • x + q • y))
        = e (p • ((1 - lam) • (μ + A g) + lam • x) + q • ((1 - lam) • (μ + A g) + lam • y)) := by rw [key]
      _ ≤ p • e ((1 - lam) • (μ + A g) + lam • x) + q • e ((1 - lam) • (μ + A g) + lam • y) :=
        he.2 (Set.mem_univ _) (Set.mem_univ _) hp hq hpq
  have h_smul_convex : ConvexOn ℝ Set.univ (fun z => (1 / lam) * I z) :=
    h_I_convex.smul h_one_div_lam_nonneg
  exact h_const_convex.add h_smul_convex

/-! ## Pi -/

/-- `E π(T g) ≤ s Mw(K) √d` for `‖T‖ ≤ s` (lem:ons:mink). -/
theorem gauge_mean_le (hd : 1 ≤ d) (K : Set (EuclideanSpace ℝ (Fin d))) (hK : Convex ℝ K) (hKc : IsClosed K)
    (hball : Metric.closedBall 0 1 ⊆ K) (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (hs : 0 ≤ s) (hT : ‖T‖ ≤ s) :
    ∫ g, gauge K (T g) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤ s * pgMw K * Real.sqrt d := by
  -- K is a neighborhood of 0 (contains the closed unit ball), hence absorbent
  have hK_nhds : K ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin d)) := by
    have hball_nhds : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin d)) :=
      Metric.closedBall_mem_nhds 0 (by norm_num : (0 : ℝ) < 1)
    exact Filter.mem_of_superset hball_nhds hball
  have hK_absorbent : Absorbent ℝ K := absorbent_nhds_zero hK_nhds
  -- gauge K is continuous (1-Lipschitz since ball 0 1 ⊆ K)
  have hK_cont : Continuous (gauge K) := by
    have h_lip : LipschitzWith (1 : ℝ≥0)⁻¹ (gauge K) :=
      hK.lipschitzWith_gauge (by norm_num : (0 : ℝ) < 1) (by
        -- Metric.ball 0 1 ⊆ K follows from hball since ball ⊆ closedBall
        exact fun x hx => hball (Metric.mem_closedBall.mpr (by
          have := Metric.mem_ball.mp hx
          exact this.le)))
    exact h_lip.continuous
  -- gauge K is convex on the whole space
  have hK_conv_on : ConvexOn ℝ Set.univ (gauge K) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    calc
      gauge K (a • x + b • y) ≤ gauge K (a • x) + gauge K (b • y) :=
        gauge_add_le hK hK_absorbent _ _
      _ = a * gauge K x + b * gauge K y := by
        simp [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb, smul_eq_mul]
  -- bound: |gauge K x| ≤ ‖x‖ (since 0 ∈ K)
  have h_bound : ∀ x, |gauge K x| ≤ (0 : ℝ) + 1 * ‖x‖ := by
    intro x
    have h_nonneg := gauge_nonneg (s := K) x
    have h_le : gauge K x ≤ ‖x‖ := by
      have := mul_gauge_le_norm (r := 1) (by
        intro y hy
        exact hball (Metric.mem_closedBall.mpr (Metric.mem_ball.mp hy).le))
        (x := x)
      simpa [one_mul] using this
    rw [abs_of_nonneg h_nonneg, zero_add, one_mul]
    exact h_le
  -- apply the mean monotonicity lemma
  have h_mono := gauss_mean_mono (gauge K) hK_conv_on hK_cont 0 1 h_bound T s hs hT
  -- h_mono : ∫ gauge K (T g) ≤ ∫ gauge K (s • g)
  -- pull out s from gauge using gauge_smul_of_nonneg
  have h_smul : ∀ g, gauge K (s • g) = s * gauge K g := by
    intro g
    simpa [smul_eq_mul] using gauge_smul_of_nonneg hs g
  have h1 : ∫ g, gauge K (T g) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
            s * ∫ g, gauge K g ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    calc
      ∫ g, gauge K (T g) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
          ∫ g, gauge K (s • g) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := h_mono
      _ = ∫ g, (s * gauge K g) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
        refine integral_congr_ae ?_
        filter_upwards with g using h_smul g
      _ = s * ∫ g, gauge K g ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) :=
        integral_const_mul s (fun g => gauge K g)
  -- relate ∫ gauge K g to pgMw K * ∫ ‖g‖
  have h_int_norm_pos : 0 < ∫ g, ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    have h_lower := normMeanLower d
    have hd_pos : 0 < (d : ℝ) / Real.sqrt ((d : ℝ) + 1) := by
      refine div_pos (by exact_mod_cast hd) ?_
      exact Real.sqrt_pos.mpr (by linarith [show (0 : ℝ) ≤ d from by exact_mod_cast Nat.zero_le d])
    linarith
  have h_pgMw_eq : ∫ g, gauge K g ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      pgMw K * ∫ g, ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    rw [pgMw]
    field_simp [ne_of_gt h_int_norm_pos]
  have h_pgMw_nonneg : 0 ≤ pgMw K := by
    have h_num : 0 ≤ ∫ g, gauge K g ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      integral_nonneg (fun g => gauge_nonneg _)
    have h_denom : 0 ≤ ∫ g, ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      integral_nonneg (fun g => norm_nonneg _)
    exact div_nonneg h_num h_denom
  have h_int_norm_le_sqrt_d : ∫ g, ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤ Real.sqrt (d : ℝ) :=
    AdversarialBco.integral_norm_stdGaussian_le d
  calc
    ∫ g, gauge K (T g) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
        s * ∫ g, gauge K g ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := h1
    _ = s * (pgMw K * ∫ g, ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) := by rw [h_pgMw_eq]
    _ = s * pgMw K * ∫ g, ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by ring
    _ ≤ s * pgMw K * Real.sqrt (d : ℝ) := by
      have h_nonneg_prod : 0 ≤ s * pgMw K := mul_nonneg hs h_pgMw_nonneg
      exact mul_le_mul_of_nonneg_left h_int_norm_le_sqrt_d h_nonneg_prod

/-- The upper tail of `π(T g)` about its mean, at the constant `1/2` (a junk bound `1` when `T = 0`). -/
theorem gauge_conc (K : Set (EuclideanSpace ℝ (Fin d))) (hK : Convex ℝ K) (hKc : IsClosed K)
    (hball : Metric.closedBall 0 1 ⊆ K) (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (ht : 0 ≤ t) :
    stdGaussian (EuclideanSpace ℝ (Fin d))
        {g | (∫ h, gauge K (T h) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) + t ≤ gauge K (T g)} ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2 / (2 * ‖T‖ ^ 2)))) := by
  have hball_mem_nhds : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin d)) :=
    Metric.closedBall_mem_nhds 0 (by norm_num : (0 : ℝ) < 1)
  have hK_mem_nhds : K ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin d)) :=
    Filter.mem_of_superset hball_mem_nhds hball
  have h_gauge_cont : Continuous (gauge K) :=
    continuous_gauge hK hK_mem_nhds
  have h_gauge_meas : Measurable (gauge K) :=
    h_gauge_cont.measurable
  have hT_meas : Measurable T :=
    T.continuous.measurable
  have hball' : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ K :=
    Metric.ball_subset_closedBall.trans hball
  have h_lip : LipschitzWith (1 : ℝ≥0) (gauge K) := by
    have := hK.lipschitzWith_gauge (by norm_num : 0 < (1 : ℝ≥0)) hball'
    simpa [show ((1 : ℝ≥0)⁻¹ : ℝ≥0) = (1 : ℝ≥0) by norm_num] using this
  have h_gc := GConc.gaussConcSharp.1
  rcases h_gc d d (0 : EuclideanSpace ℝ (Fin d)) T (gauge K) (1 : ℝ≥0) h_lip with ⟨h_int, h_bound⟩
  have h_bound_t := (h_bound t ht).left
  set ν := (stdGaussian (EuclideanSpace ℝ (Fin d))).map fun g => (0 : EuclideanSpace ℝ (Fin d)) + T g with hν_def
  set c := ∫ g, gauge K (T g) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) with hc_def
  have h_int_c : ∫ y, gauge K y ∂ν = c := by
    rw [hν_def, hc_def]
    have hφ_meas : AEMeasurable (fun g : EuclideanSpace ℝ (Fin d) => (0 : EuclideanSpace ℝ (Fin d)) + T g)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      ((measurable_const (a := (0 : EuclideanSpace ℝ (Fin d)))).add hT_meas).aemeasurable
    have h_gauge_aestrongly : AEStronglyMeasurable (gauge K) ν := by
      rw [hν_def]
      exact h_gauge_meas.aestronglyMeasurable
    calc
      ∫ y, gauge K y ∂ν = ∫ y, gauge K y ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).map fun g => (0 : EuclideanSpace ℝ (Fin d)) + T g) := rfl
      _ = ∫ g, gauge K ((fun g' => (0 : EuclideanSpace ℝ (Fin d)) + T g') g) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
        rw [integral_map hφ_meas h_gauge_aestrongly]
      _ = ∫ g, gauge K (T g) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by simp
      _ = c := rfl
  have h_bound_simp : ν.real {x | c + t ≤ gauge K x} ≤ Real.exp (-(t ^ 2 / (2 * ‖T‖ ^ 2))) := by
    have h_set_eq : {x | t ≤ gauge K x - ∫ y, gauge K y ∂ν} = {x | c + t ≤ gauge K x} := by
      ext x
      simp [h_int_c]
      exact ⟨by intro h; linarith, by intro h; linarith⟩
    rw [h_set_eq] at h_bound_t
    have h_exp_eq : (-(1 / 2 * t ^ 2) / (((1 : ℝ≥0) : ℝ) * ‖T‖) ^ 2) = (-(t ^ 2 / (2 * ‖T‖ ^ 2))) := by
      simp
      ring
    rw [h_exp_eq] at h_bound_t
    exact h_bound_t
  have h_set_meas : MeasurableSet {x | c + t ≤ gauge K x} := by
    have h_closed : IsClosed {x | c + t ≤ gauge K x} := by
      have h_closed_set : IsClosed {y : ℝ | c + t ≤ y} := isClosed_Ici
      exact h_closed_set.preimage h_gauge_cont
    exact h_closed.measurableSet
  have h_ν_eq : ν {x | c + t ≤ gauge K x} = (stdGaussian (EuclideanSpace ℝ (Fin d))) (T ⁻¹' {x | c + t ≤ gauge K x}) := by
    rw [hν_def]
    have h_preimage : (fun g : EuclideanSpace ℝ (Fin d) => (0 : EuclideanSpace ℝ (Fin d)) + T g) ⁻¹' {x | c + t ≤ gauge K x} =
      T ⁻¹' {x | c + t ≤ gauge K x} := by
      ext g; simp
    have hf_meas : Measurable (fun g : EuclideanSpace ℝ (Fin d) => (0 : EuclideanSpace ℝ (Fin d)) + T g) :=
      (measurable_const (a := (0 : EuclideanSpace ℝ (Fin d)))).add hT_meas
    rw [Measure.map_apply hf_meas h_set_meas, h_preimage]
  have h_target_set_eq : T ⁻¹' {x | c + t ≤ gauge K x} = {g | (∫ h, gauge K (T h) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) + t ≤ gauge K (T g)} := by
    ext g
    simp [hc_def]
  rw [h_target_set_eq] at h_ν_eq
  have h_measure_ne_top : (stdGaussian (EuclideanSpace ℝ (Fin d))) {g | (∫ h, gauge K (T h) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) + t ≤ gauge K (T g)} ≠ ∞ := by
    have : IsProbabilityMeasure (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
      infer_instance
    exact measure_ne_top _ _
  calc
    (stdGaussian (EuclideanSpace ℝ (Fin d))) {g | (∫ h, gauge K (T h) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) + t ≤ gauge K (T g)}
        = ENNReal.ofReal ((stdGaussian (EuclideanSpace ℝ (Fin d))).real {g | (∫ h, gauge K (T h) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) + t ≤ gauge K (T g)}) := by
      rw [MeasureTheory.ofReal_measureReal h_measure_ne_top]
    _ ≤ ENNReal.ofReal (Real.exp (-(t ^ 2 / (2 * ‖T‖ ^ 2)))) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have h_real_eq : ν.real {x | c + t ≤ gauge K x} = (stdGaussian (EuclideanSpace ℝ (Fin d))).real {g | (∫ h, gauge K (T h) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) + t ≤ gauge K (T g)} := by
        rw [Measure.real, Measure.real, h_ν_eq]
      rw [← h_real_eq]
      exact h_bound_simp

/-- `|1.27 √(d + 1)/d · √d| ≤ 2 √L` for `d ≥ 1`, `L ≥ 1`: the mean of the gauge at the spread `1/(2 √L)` is at most
`1`. -/
theorem mw_small (hd : 1 ≤ d) (Le : ℝ) (hLe : 1 ≤ Le) : df2Mw d * Real.sqrt d ≤ 2 * Real.sqrt Le := by
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_nonneg : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have hd_pos : 0 < (d : ℝ) := by
    have : 0 < (d : ℕ) := Nat.one_pos.trans_le hd
    exact_mod_cast this
  have h_sqrt_Le_ge_one : 1 ≤ Real.sqrt Le := by
    calc
      1 = Real.sqrt (1 : ℝ) := by norm_num
      _ ≤ Real.sqrt Le := Real.sqrt_le_sqrt hLe
  have h_two_le : (2 : ℝ) ≤ 2 * Real.sqrt Le := by
    nlinarith
  have h_sq_bound : (d : ℝ) + 1 ≤ 2 * (d : ℝ) := by
    nlinarith
  have h_sqrt_bound : Real.sqrt ((d : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt (d : ℝ) := by
    calc
      Real.sqrt ((d : ℝ) + 1) ≤ Real.sqrt (2 * (d : ℝ)) := Real.sqrt_le_sqrt h_sq_bound
      _ = Real.sqrt 2 * Real.sqrt (d : ℝ) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h_main : df2Mw d * Real.sqrt (d : ℝ) ≤ 1.27 * Real.sqrt 2 := by
    dsimp [df2Mw]
    have h_num_ineq : 1.27 * Real.sqrt ((d : ℝ) + 1) * Real.sqrt (d : ℝ) ≤
        1.27 * (Real.sqrt 2 * Real.sqrt (d : ℝ)) * Real.sqrt (d : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      refine mul_le_mul_of_nonneg_left h_sqrt_bound (by norm_num : 0 ≤ (1.27 : ℝ))
    calc
      (1.27 * Real.sqrt ((d : ℝ) + 1) / (d : ℝ)) * Real.sqrt (d : ℝ) =
          1.27 * Real.sqrt ((d : ℝ) + 1) * Real.sqrt (d : ℝ) / (d : ℝ) := by
        rw [div_mul_eq_mul_div]
      _ ≤ 1.27 * (Real.sqrt 2 * Real.sqrt (d : ℝ)) * Real.sqrt (d : ℝ) / (d : ℝ) :=
        div_le_div_of_nonneg_right h_num_ineq hd_nonneg
      _ = 1.27 * Real.sqrt 2 * ((Real.sqrt (d : ℝ)) ^ 2) / (d : ℝ) := by ring
      _ = 1.27 * Real.sqrt 2 * (d : ℝ) / (d : ℝ) := by
        rw [Real.sq_sqrt hd_nonneg]
      _ = 1.27 * Real.sqrt 2 := by
        field_simp [hd_pos.ne.symm]
  have h_num : 1.27 * Real.sqrt 2 ≤ (2 : ℝ) := by
    have h_sq : (1.27 * Real.sqrt 2)^2 ≤ (2 : ℝ)^2 := by
      have h_sq_sqrt2 : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
      nlinarith
    have h_nonneg_val : 0 ≤ 1.27 * Real.sqrt 2 := by positivity
    have h_two_nonneg : 0 ≤ (2 : ℝ) := by norm_num
    nlinarith
  calc
    df2Mw d * Real.sqrt (d : ℝ) ≤ 1.27 * Real.sqrt 2 := h_main
    _ ≤ (2 : ℝ) := h_num
    _ ≤ 2 * Real.sqrt Le := h_two_le

/-- The operator norm from a quadratic bound: `|A w|² ≤ k |w|²` gives `‖A‖ ≤ √k`. -/
theorem toEuclideanCLM_norm_le (A : Matrix (Fin d) (Fin d) ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hA : ∀ w, (A *ᵥ w) ⬝ᵥ (A *ᵥ w) ≤ k * (w ⬝ᵥ w)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ Real.sqrt k := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg k) ?_
  intro x
  have hx_nonneg : 0 ≤ ‖x‖ := norm_nonneg _
  have h_sqrt_nonneg : 0 ≤ Real.sqrt k := Real.sqrt_nonneg k
  have h_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ ^ 2 ≤ (Real.sqrt k * ‖x‖) ^ 2 := by
    calc
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ ^ 2 = inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) A x) (Matrix.toEuclideanCLM (𝕜 := ℝ) A x) := by
        rw [real_inner_self_eq_norm_sq]
      _ = (Matrix.toEuclideanCLM (𝕜 := ℝ) A x).ofLp ⬝ᵥ star ((Matrix.toEuclideanCLM (𝕜 := ℝ) A x).ofLp) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
      _ = (Matrix.toEuclideanCLM (𝕜 := ℝ) A x).ofLp ⬝ᵥ (Matrix.toEuclideanCLM (𝕜 := ℝ) A x).ofLp := by
        simp
      _ = (A.mulVec (x.ofLp)) ⬝ᵥ (A.mulVec (x.ofLp)) := by
        rw [Matrix.toEuclideanCLM_toLp]
      _ ≤ k * ((x.ofLp) ⬝ᵥ (x.ofLp)) := hA (x.ofLp)
      _ = k * (x.ofLp ⬝ᵥ star (x.ofLp)) := by
        simp
      _ = k * (inner ℝ x x) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
      _ = k * ‖x‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
      _ = (Real.sqrt k * ‖x‖) ^ 2 := by
        calc
          k * ‖x‖ ^ 2 = (Real.sqrt k) ^ 2 * ‖x‖ ^ 2 := by rw [Real.sq_sqrt hk]
          _ = (Real.sqrt k * ‖x‖) ^ 2 := by ring
  have h_nonneg_left : 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ := norm_nonneg _
  have h_nonneg_right : 0 ≤ Real.sqrt k * ‖x‖ := mul_nonneg h_sqrt_nonneg hx_nonneg
  nlinarith

/-- The states of spread at most `k`: a closed set of matrices. -/
theorem isClosed_spread (k : ℝ) :
    IsClosed {A : Matrix (Fin d) (Fin d) ℝ | ∀ w, (A *ᵥ w) ⬝ᵥ (A *ᵥ w) ≤ k * (w ⬝ᵥ w)} := by
  rw [Set.ofPred_forall]
  refine isClosed_iInter (fun w => ?_)
  refine isClosed_le ?_ ?_
  · fun_prop
  · exact continuous_const

/-! ## Noise and Gauss -/

/-- Noise in one round: `P(|e| > √L) ≤ 2 exp(-L)` when `E[exp(e²) | m] ≤ 2`. -/
theorem noise_round {Ω : Type} [m0 : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ m0) (e : Ω → ℝ) (he : Measurable[m0] e)
    (hint : Integrable (fun ω => Real.exp (e ω ^ 2)) μ)
    (hexp : μ[fun ω => Real.exp (e ω ^ 2) | m] ≤ᵐ[μ] fun _ => 2) (L : ℝ) (hL : 0 ≤ L) :
    μ {ω | Real.sqrt L < |e ω|} ≤ ENNReal.ofReal (2 * Real.exp (-L)) := by
  have h2 : ∫ ω, Real.exp (e ω ^ 2) ∂μ ≤ 2 := by
    rw [← integral_condExp hm]
    calc ∫ ω, (μ[fun ω => Real.exp (e ω ^ 2) | m]) ω ∂μ ≤ ∫ _, (2 : ℝ) ∂μ :=
          integral_mono_ae integrable_condExp (integrable_const _) hexp
      _ = 2 := by simp
  have h := @noiseTail Ω m0 μ _ e he.aemeasurable hint h2 (Real.sqrt L) (Real.sqrt_nonneg L)
  rw [Real.sq_sqrt hL] at h
  exact (measure_mono fun ω (hω : Real.sqrt L < |e ω|) => le_of_lt hω).trans h

/-- Gauss in one round: `P(|ξ|² > (8d/3) L) ≤ 2 exp(-L)` for `ξ` standard Gaussian. -/
theorem gauss_round (hd : 1 ≤ d) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Fin d → ℝ)
    (hξ : Measurable ξ) (hlaw : μ.map ξ = Measure.pi fun _ : Fin d => gaussianReal 0 1) (L : ℝ) :
    μ {ω | 8 * d / 3 * L < ξ ω ⬝ᵥ ξ ω} ≤ ENNReal.ofReal (2 * Real.exp (-L)) := by
  set t := 8 * (d : ℝ) / 3 * L with ht
  have hdpos : (0 : ℝ) < d := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd_ne_zero : (d : ℝ) ≠ 0 := by linarith
  -- The set {ω | t < ξ ω ⬝ᵥ ξ ω} is the preimage under ξ
  have h_meas_set : MeasurableSet {x : Fin d → ℝ | t < x ⬝ᵥ x} := by
    have h_meas_dot : Measurable (fun x : Fin d → ℝ => x ⬝ᵥ x) := by
      unfold dotProduct
      refine Finset.measurable_sum _ ?_
      intro i hi
      have h_proj : Measurable (fun x : Fin d → ℝ => x i) := measurable_pi_apply i
      exact (h_proj.mul h_proj)
    have h_set : MeasurableSet (Set.Ioi t) := measurableSet_Ioi
    have : {x : Fin d → ℝ | t < x ⬝ᵥ x} = (fun x : Fin d → ℝ => x ⬝ᵥ x) ⁻¹' (Set.Ioi t) := by
      ext x; simp
    rw [this]
    exact MeasurableSet.preimage h_set h_meas_dot
  -- Step 1: μ {ω | t < ξ ω ⬝ᵥ ξ ω} = (μ.map ξ) {x | t < x ⬝ᵥ x}
  have h_preimage : {ω | t < ξ ω ⬝ᵥ ξ ω} = ξ ⁻¹' {x : Fin d → ℝ | t < x ⬝ᵥ x} := by
    ext ω; simp
  have h_step1 : μ {ω | t < ξ ω ⬝ᵥ ξ ω} = (μ.map ξ) {x : Fin d → ℝ | t < x ⬝ᵥ x} := by
    rw [h_preimage, Measure.map_apply hξ h_meas_set]
  -- Step 2: = (Measure.pi ...) {x | t < x ⬝ᵥ x}
  have h_step2 : (μ.map ξ) {x : Fin d → ℝ | t < x ⬝ᵥ x} =
      (Measure.pi fun _ : Fin d => gaussianReal 0 1) {x : Fin d → ℝ | t < x ⬝ᵥ x} := by
    rw [hlaw]
  -- Step 3: Relate {x | t < x ⬝ᵥ x} to {W | t ≤ ‖W‖ ^ 2}
  -- Key identity: x ⬝ᵥ x = ‖WithLp.toLp 2 x‖ ^ 2
  have h_dot_norm (x : Fin d → ℝ) : x ⬝ᵥ x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
    calc
      x ⬝ᵥ x = ((WithLp.toLp 2 x).ofLp : Fin d → ℝ) ⬝ᵥ (WithLp.toLp 2 x).ofLp := by
        simp
      _ = inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 x) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp
      _ = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
        rw [real_inner_self_eq_norm_sq]
  have h_subset : {x : Fin d → ℝ | t < x ⬝ᵥ x} ⊆
      (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' {W | t ≤ ‖W‖ ^ 2} := by
    intro x hx
    simp at hx ⊢
    have : t < x ⬝ᵥ x := hx
    rw [h_dot_norm x] at this
    linarith
  -- Step 4: By measure monotonicity
  have h_step4 : (Measure.pi fun _ : Fin d => gaussianReal 0 1) {x : Fin d → ℝ | t < x ⬝ᵥ x} ≤
      (Measure.pi fun _ : Fin d => gaussianReal 0 1)
        ((WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' {W | t ≤ ‖W‖ ^ 2}) := by
    apply measure_mono h_subset
  -- Step 5: Use map_pi_eq_stdGaussian
  have h_meas_S : MeasurableSet {W : EuclideanSpace ℝ (Fin d) | t ≤ ‖W‖ ^ 2} := by
    have h_cont : Continuous (fun W : EuclideanSpace ℝ (Fin d) => ‖W‖ ^ 2) := by
      continuity
    have h_set : MeasurableSet (Set.Ici t) := measurableSet_Ici
    have : {W : EuclideanSpace ℝ (Fin d) | t ≤ ‖W‖ ^ 2} =
        (fun W : EuclideanSpace ℝ (Fin d) => ‖W‖ ^ 2) ⁻¹' (Set.Ici t) := by
      ext W; simp
    rw [this]
    exact MeasurableSet.preimage h_set h_cont.measurable
  have h_map : (Measure.pi fun _ : Fin d => gaussianReal 0 1)
      ((WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' {W | t ≤ ‖W‖ ^ 2}) =
      stdGaussian (EuclideanSpace ℝ (Fin d)) {W | t ≤ ‖W‖ ^ 2} := by
    rw [← ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin d)]
    rw [Measure.map_apply (WithLp.measurable_toLp 2 (Fin d → ℝ)) h_meas_S]
  -- Step 6: Use gaussTailT2
  have h_step6 : stdGaussian (EuclideanSpace ℝ (Fin d)) {W | t ≤ ‖W‖ ^ 2} ≤
      ENNReal.ofReal (2 * Real.exp (-(3 * t / (8 * (d : ℝ))))) :=
    gaussTailT2 d t hd
  -- Step 7: Compute -(3 * t / (8 * d)) = -L
  have h_final : -(3 * t / (8 * (d : ℝ))) = -L := by
    dsimp [t]
    field_simp [hd_ne_zero]
  -- Combine everything
  calc
    μ {ω | 8 * d / 3 * L < ξ ω ⬝ᵥ ξ ω} = μ {ω | t < ξ ω ⬝ᵥ ξ ω} := by
      simp [t]
    _ = (μ.map ξ) {x : Fin d → ℝ | t < x ⬝ᵥ x} := h_step1
    _ = (Measure.pi fun _ : Fin d => gaussianReal 0 1) {x : Fin d → ℝ | t < x ⬝ᵥ x} := h_step2
    _ ≤ (Measure.pi fun _ : Fin d => gaussianReal 0 1)
        ((WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' {W | t ≤ ‖W‖ ^ 2}) := h_step4
    _ = stdGaussian (EuclideanSpace ℝ (Fin d)) {W | t ≤ ‖W‖ ^ 2} := h_map
    _ ≤ ENNReal.ofReal (2 * Real.exp (-(3 * t / (8 * (d : ℝ))))) := h_step6
    _ = ENNReal.ofReal (2 * Real.exp (-L)) := by rw [h_final]

end AdversarialBco.Poly.EvGY
