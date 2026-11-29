/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Grow.Arith
public import AdversarialBco.StatementMatched
public import AdversarialBco.UnifiedLower.Prog
public import AdversarialBco.StatementV25

@[expose] public section

/-!
# The strategy of the growing lower bound reads no history

The strategy of `TheoremGrowG` is the static dent: a tip `θ` on the sphere of radius `1/2` and a clamped Gaussian
noise sequence `z`, both chosen before the game (`stratG P θ z`, Grow/Prob.lean), pulled back by the affine position
of the body (`pullStrat T`, Lower/Aff.lean). Its loss of round `t` reads neither the points played before `t` nor the
observations, so this adversary has losses fixed in advance.

* `stratG_history_free`: `stratG P θ z t x o` does not depend on `x` nor on `o`;
* `pullStrat_history_free`: the pull-back by an affine equivalence keeps a strategy free of the history in the rounds
  `t < n`;
* `growBody_mid_stratG`: the bound of the static game on a body in position (Route G, Grow/Prob.lean), with the
  strategy `stratG P θ z` of its proof named;
* `growG_prob_fixed`: the growing lower bound on every body of `BodyU`, with the strategy free of the history in the
  rounds `t < n`, in `StratsLowU K n r0`, from `growBody_mid_stratG` on the body in position;
* `Grow.theoremGrowFixed`: `TheoremGrowFixed` (StatementV25.lean) from `growG_prob_fixed`;
* `Grow.growFixedProg_of_growFixed`, `Grow.theoremGrowFixedProg`: `TheoremGrowFixedProg` from `TheoremGrowFixed`, by
  the closed loop of the strategy with the program.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal RealInnerProductSpace

namespace AdversarialBco.V25

open RealRAM AdversarialBco.Lower AdversarialBco.Lower.Bayes AdversarialBco.Lower.Stop AdversarialBco.Lower.Top
  AdversarialBco.UnifiedLower AdversarialBco.UnifiedLower.Body AdversarialBco.Grow Minimax

variable {d : ℕ}

/-! ## No history -/

/-- The strategy of a tip and a noise sequence reads no history: its loss of round `t` does not depend on the points
played before `t` nor on the observations. -/
theorem stratG_history_free (P : GP) (θ : E d) (z : ℕ → ℝ) (t : ℕ) (x x' : Fin t → E d) (o o' : Fin t → ℝ) :
    stratG P θ z t x o = stratG P θ z t x' o' :=
  funext fun y => (stratG_apply P θ z t x o y).trans (stratG_apply P θ z t x' o' y).symm

/-- The pull-back of a strategy by an affine equivalence keeps it free of the history in the rounds `t < n`. -/
theorem pullStrat_history_free (T : E d ≃ᵃ[ℝ] E d) {σ : Strategy d} {n : ℕ}
    (hσ : ∀ t < n, ∀ (x x' : Fin t → E d) (o o' : Fin t → ℝ), σ t x o = σ t x' o') :
    ∀ t < n, ∀ (x x' : Fin t → E d) (o o' : Fin t → ℝ), pullStrat T σ t x o = pullStrat T σ t x' o' := by
  intro t ht x x' o o'
  show (fun z => σ t (fun i => T (x i)) o (T z)) = fun z => σ t (fun i => T (x' i)) o' (T z)
  rw [hσ t ht (fun i => T (x i)) (fun i => T (x' i)) o o']

/-! ## The growing lower bound on a body in position, the strategy exposed -/

section Mid

variable {n : ℕ} {P : GP} {R0 B η ℓc : ℝ} {Ω : Type} [MeasurableSpace Ω]

/-- **The growing lower bound on a body in position, the strategy exposed.** A tip `θ` and a noise sequence `z` such
that `stratG P θ z` is in `StratsMid K n L_D` and
`P(Reg_n ≥ (1 - η) M₀) ≥ q₀ e^{-(B + (2B)^{1/2})/q₀}` over the learner's seed, with the regret measurable and
nonnegative at every seed (Route G: `stratG_mid`, `regretAd_stratG` and `prob_shift_ge` of Grow/Prob.lean). -/
theorem growBody_mid_stratG (hR : RouteG d n P R0 B η ℓc) {K : Set (E d)} (hK : Convex ℝ K)
    (hK1 : Metric.closedBall (0 : E d) (1 / 2) ⊆ K) (hK2 : K ⊆ Metric.closedBall 0 R0) (μ : Measure Ω)
    [IsProbabilityMeasure μ] {pol : Learner Ω d} (hpol : IsLearnerAd K n pol) (hq0 : 0 < qZero d n P η ℓc) :
    ∃ (θ : E d) (z : ℕ → ℝ), stratG P θ z ∈ StratsMid K n (P.g / P.k * (5 * Real.sqrt d) * frameC d) ∧
      Measurable (fun ω => regretAd K (stratG P θ z) (fun t => pol t ω) n) ∧
      (∀ ω, 0 ≤ regretAd K (stratG P θ z) (fun t => pol t ω) n) ∧
      ENNReal.ofReal (qZero d n P η ℓc * Real.exp (-(B + Real.sqrt (2 * B)) / qZero d n P η ℓc)) ≤
        μ {ω | (1 - η) * mZero d n P ≤ regretAd K (stratG P θ z) (fun t => pol t ω) n} := by
  have hG := isProbabilityMeasure_gameLaw (tipLaw d) μ
  have hg := hR.g_pos.le
  have hk := hR.k_pos.le
  have hpolB : IsLearnerAd (Metric.closedBall 0 R0) n pol := fun t ht =>
    ⟨(hpol t ht).1, fun ω x o => hK2 ((hpol t ht).2 ω x o)⟩
  have hpm : ∀ t < n, Measurable fun p : Ω × (Fin t → E d) × (Fin t → ℝ) => pol t p.1 p.2.1 p.2.2 :=
    fun t ht => (hpol t ht).1
  set θG := (1 - η) * mZero d n P with hθG
  set q0 := qZero d n P η ℓc with hq0_def
  set p0 := q0 * Real.exp (-(B + Real.sqrt (2 * B)) / q0) with hp0
  have hℓ : 0 ≤ ℓc := by
    have : 0 ≤ wG d P := by
      have := hR.sc_pos
      have := div_nonneg hg hk
      have := hR.d_pos
      unfold wG
      positivity
    linarith [hR.w_le]
  -- the event of the clamped regret
  have hmc : Measurable fun s : Sample d Ω => (s.1, clampZ ℓc s.2.1, s.2.2) :=
    measurable_fst.prodMk (((measurable_clampZ _).comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  set Ac := {s : Sample d Ω | θG ≤ regGG P pol n (s.1, clampZ ℓc s.2.1, s.2.2)} with hAc
  have hAcm : MeasurableSet Ac := measurableSet_le measurable_const ((measurable_regGG hg hk hpm).comp hmc)
  have hEm : MeasurableSet (eventG P pol n θG ℓc) := by
    have : eventG P pol n θG ℓc = {s : Sample d Ω | θG ≤ regGG P pol n s} ∩
        ⋂ i ∈ range n, {s : Sample d Ω | |s.2.1 i| ≤ ℓc} := by
      ext s
      simp [eventG]
    rw [this]
    exact (measurableSet_le measurable_const (measurable_regGG hg hk hpm)).inter
      (Finset.measurableSet_biInter _ fun i _ => measurableSet_le (measurable_noise i).abs measurable_const)
  have hEA : eventG P pol n θG ℓc ⊆ Ac := fun s hs => by
    obtain ⟨h1, h2⟩ := hs
    show θG ≤ regGG P pol n (s.1, clampZ ℓc s.2.1, s.2.2)
    rw [regGG_congr P pol n s.1 (z := clampZ ℓc s.2.1) (z' := s.2.1)
      (fun i hi => clampZ_of_abs_le (h2 i hi)) s.2.2]
    exact h1
  -- the change of measure
  have hW := abs_mG_le (pol := pol) (n := n) hg hk hR.sc_pos hR.R0_nonneg hpolB B
  have hbud := budget_mG μ hg hk hR.sc_pos hpm hR.B_nonneg hW
  have hcm := measure_ge_shift (tipLaw d) μ (measurable_mG hg hk hpm B) (mG_readsBefore P pol n B) hW n hbud
    hEm hq0 (prob_shift_ge hR μ hpolB)
  have hPA : ENNReal.ofReal p0 ≤ gameLaw (tipLaw d) μ Ac := hcm.trans (measure_mono hEA)
  -- the derandomisation
  have hassoc : Measurable fun p : (E d × (ℕ → ℝ)) × Ω => ((p.1.1, p.1.2, p.2) : Sample d Ω) :=
    (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hGm : Measurable fun p : (E d × (ℕ → ℝ)) × Ω => Ac.indicator (1 : Sample d Ω → ℝ) (p.1.1, p.1.2, p.2) :=
    (measurable_const.indicator hAcm).comp hassoc
  have hGb : ∀ p : (E d × (ℕ → ℝ)) × Ω, |Ac.indicator (1 : Sample d Ω → ℝ) (p.1.1, p.1.2, p.2)| ≤ 1 := fun p => by
    by_cases hp : ((p.1.1, p.1.2, p.2) : Sample d Ω) ∈ Ac
    · rw [Set.indicator_of_mem hp, Pi.one_apply, abs_one]
    · rw [Set.indicator_of_notMem hp, abs_zero]
      norm_num
  have hN : ((tipLaw d).prod gaussStream) {a : E d × (ℕ → ℝ) | ‖a.1‖ ≠ 1 / 2} = 0 := by
    have hs : {a : E d × (ℕ → ℝ) | ‖a.1‖ ≠ 1 / 2} = {θ : E d | ‖θ‖ ≠ 1 / 2} ×ˢ Set.univ := by
      ext a
      simp
    rw [hs, Measure.prod_prod, tipLaw_sphere hR.cells.one_le_d, zero_mul]
  obtain ⟨a, haN, ha⟩ := exists_good_point ((tipLaw d).prod gaussStream) μ hGm hGb hN
  have ha1 : ‖a.1‖ = 1 / 2 := by
    by_contra h
    exact haN h
  have hxo : a.1 ∈ K := hK1 (by rw [Metric.mem_closedBall, dist_zero_right, ha1])
  have hz : ∀ i, |P.sc * clampZ ℓc a.2 i| ≤ 1 / 8 := fun i => by
    rw [abs_mul, abs_of_pos hR.sc_pos]
    exact (mul_le_mul_of_nonneg_left (abs_clampZ_le hℓ a.2 i) hR.sc_pos.le).trans hR.clamp
  have hσ := stratG_mid hg hk hR.b_eq hK hK2 hR.leg n a.1 (clampZ ℓc a.2) hz
  have hω : ∀ ω, regretAd K (stratG P a.1 (clampZ ℓc a.2)) (fun t => pol t ω) n =
      regGG P pol n (a.1, clampZ ℓc a.2, ω) := fun ω => regretAd_stratG hg hk pol n hxo _ ω
  have hmω : Measurable fun ω : Ω => regGG P pol n (a.1, clampZ ℓc a.2, ω) :=
    (measurable_regGG hg hk hpm).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  refine ⟨a.1, clampZ ℓc a.2, hσ, ?_, fun ω => ?_, ?_⟩
  · simp only [hω]
    exact hmω
  · rw [hω]
    exact Finset.sum_nonneg fun t _ => dentG_nonneg hg hk _ _
  · simp only [hω]
    set Bω := {ω : Ω | θG ≤ regGG P pol n (a.1, clampZ ℓc a.2, ω)} with hBω
    have hB : MeasurableSet Bω := measurableSet_le measurable_const hmω
    have h1 : ∫ p, Ac.indicator (1 : Sample d Ω → ℝ) (p.1.1, p.1.2, p.2) ∂((tipLaw d).prod gaussStream).prod μ =
        (gameLaw (tipLaw d) μ).real Ac :=
      (integral_gameLaw_assoc (tipLaw d) μ (Ac.indicator 1)).symm.trans (integral_indicator_one hAcm)
    have h2 : ∫ ω, Ac.indicator (1 : Sample d Ω → ℝ) (a.1, a.2, ω) ∂μ = μ.real Bω := by
      rw [← integral_indicator_one hB]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      beta_reduce
      by_cases hωB : ω ∈ Bω
      · rw [Set.indicator_of_mem hωB, Set.indicator_of_mem (show ((a.1, a.2, ω) : Sample d Ω) ∈ Ac from hωB)]
        rfl
      · rw [Set.indicator_of_notMem hωB,
          Set.indicator_of_notMem (show ((a.1, a.2, ω) : Sample d Ω) ∉ Ac from hωB)]
    have ha' : (gameLaw (tipLaw d) μ).real Ac ≤ μ.real Bω := by
      rw [← h1, ← h2]
      exact ha
    calc ENNReal.ofReal p0 ≤ gameLaw (tipLaw d) μ Ac := hPA
      _ = ENNReal.ofReal ((gameLaw (tipLaw d) μ).real Ac) := (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (μ.real Bω) := ENNReal.ofReal_le_ofReal ha'
      _ = μ Bω := ofReal_measureReal (measure_ne_top _ _)

end Mid

/-! ## The growing lower bound on every body, the strategy free of the history -/

/-- **The growing lower bound on every body, the strategy free of the history.** The pull-back of `stratG P θ z` by
the position of the body is in `StratsLowU K n r0`, its loss of each round `t < n` reads no history, and the regret
against it is measurable, nonnegative and at least `8·10^-6 d (n log (1/δ))^{1/2} / (log d (log n)^{1/2})` with
probability more than `δ`, from `growBody_mid_stratG` on the body in position. -/
theorem growG_prob_fixed {n : ℕ} (hd : 4000000 ≤ d) {K : Set (E d)} {a : E d} {r0 R0 : ℝ} (hb : BodyU K a r0 R0)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {pol : Learner Ω d}
    (hpol : IsLearnerAd K n pol) {δ : ℝ} (hδ : 0 < δ) (hℓ : 60 ≤ Real.log (1 / δ))
    (hn : (d : ℝ) ^ 6 * Real.log (1 / δ) ≤ n) :
    ∃ p : ENNReal, ENNReal.ofReal δ < p ∧ ∃ σ ∈ StratsLowU K n r0,
      (∀ t < n, ∀ (x x' : Fin t → E d) (o o' : Fin t → ℝ), σ t x o = σ t x' o') ∧
      Measurable (fun ω => regretAd K σ (fun t => pol t ω) n) ∧
      (∀ ω, 0 ≤ regretAd K σ (fun t => pol t ω) n) ∧
      p ≤ μ {ω | 8 / 10 ^ 6 * d * Real.sqrt (n * Real.log (1 / δ)) / (Real.log d * Real.sqrt (Real.log n)) ≤
        regretAd K σ (fun t => pol t ω) n} := by
  set ℓ := Real.log (1 / δ) with hℓdef
  obtain ⟨T, hKc, hK1, hK2, hT⟩ := position_facts hd hb
  obtain ⟨hR1, -⟩ := posR_bounds hd
  have hR := routeG_pG hd hℓ hn
  have hq := qZero_ge hd hℓ hn
  obtain ⟨θ, z, hσ', hm, hnn, hge⟩ :=
    growBody_mid_stratG hR hKc hK1 hK2 μ (isLearnerAd_push T hpol) (by linarith)
  have hr0 := hb.1
  have hLD0 : 0 ≤ (pG d n ℓ).g / (pG d n ℓ).k * (5 * Real.sqrt d) * frameC d := by
    have := (gG_pos hd hℓ hn).le
    have := kG_ge hd
    show 0 ≤ gG d n ℓ / kG d * (5 * Real.sqrt d) * (2 * Real.sqrt ((d : ℝ) + 2))
    positivity
  have hpull := pullStrat_mem_mid T (M := posR d / r0) hLD0 hT hσ'
  have hp0 : 0 < qZero d n (pG d n ℓ) (1 / 5) (ellB n) *
      Real.exp (-(bG ℓ + Real.sqrt (2 * bG ℓ)) / qZero d n (pG d n ℓ) (1 / 5) (ellB n)) := by
    have : 0 < qZero d n (pG d n ℓ) (1 / 5) (ellB n) := by linarith
    positivity
  refine ⟨_, (ENNReal.ofReal_lt_ofReal_iff hp0).2 (delta_lt hδ hℓ hq), pullStrat T (stratG (pG d n ℓ) θ z),
    stratsMid_lowU hr0 ?_ hpull, pullStrat_history_free T fun t _ => stratG_history_free (pG d n ℓ) θ z t, ?_,
    fun ω => ?_, hge.trans (measure_mono fun ω hω => ?_)⟩
  · have hlip : gG d n ℓ / kG d * (5 * Real.sqrt d) * frameC d * posR d ≤ 1 / 8 := lipG_le hd hℓ hn
    change gG d n ℓ / kG d * (5 * Real.sqrt d) * frameC d * (posR d / r0) ≤ 1 / (4 * r0)
    rw [← mul_div_assoc, div_le_div_iff₀ hr0 (by positivity)]
    nlinarith
  · simpa only [regretAd_pushLearner] using hm
  · simpa only [regretAd_pushLearner] using hnn ω
  · simp only [Set.mem_ofPred_eq, regretAd_pushLearner] at hω ⊢
    exact (target_le hd hℓ hn).trans hω

end AdversarialBco.V25

/-! ## The growing lower bound against losses fixed in advance (`TheoremGrowFixed`, `TheoremGrowFixedProg`) -/

namespace AdversarialBco.Grow

open RealRAM AdversarialBco.Lower AdversarialBco.UnifiedLower Fixed

/-- **The growing lower bound against losses fixed in advance** (`TheoremGrowFixed`, StatementV25.lean). -/
theorem theoremGrowFixed : TheoremGrowFixed := by
  intro d _ n _ a r0 R0 K hb Ω _ μ _ pol hpol δ hδ hd hℓ hn
  obtain ⟨p, hp, σ, hσ, hfix, hm, hnn, hge⟩ := V25.growG_prob_fixed hd hb μ hpol hδ hℓ hn
  exact ⟨p, hp, σ, ⟨hσ, hfix⟩, hm, hnn, hge⟩

open BitRAM BitRAMO Unified UnifiedLower.Prog UnifiedLower.LowerSanity in
/-- `TheoremGrowFixedProg` from `TheoremGrowFixed`, as `TheoremGrowGProg` from `TheoremGrowG`:
the learner of a program that meets `MachineOK` meets a strategy with losses fixed in advance, whose closed loop with
the program is an environment of `TheoremUnified` with the program's windows and the noise `0`, and the regrets agree
coin sequence by coin sequence. -/
theorem growFixedProg_of_growFixed (hG : TheoremGrowFixed) : TheoremGrowFixedProg := by
  intro P d hd n hn δ r0 R0 hδ0 hδ1 hr0 hr0R a K hKc hKv hK1 hK2 orc _ B D D' hM δ' h0 h1 h2 h3
  have hs0 : (initU d n δ r0 R0 a).rounds = 0 := rfl
  have hb := bodyU_of_unified hr0 hr0R a hKc hKv hK1 hK2
  have hpol := progLearner_isLearner hKv hM hs0
  obtain ⟨p, hp, σ, hσ, hm, hnn, hge⟩ := hG d hd n hn (toE a) r0 R0 K hb (ℕ → Bool) _ coinStream inferInstance
    (progLearner P (initU d n δ r0 R0 a) orc) hpol δ' h0 h1 h2 h3
  refine ⟨p, hp, σ, clLoss P (initU d n δ r0 R0 a) orc σ, hσ, closedLoop_cl _ _ _ _ hσ.1, noisyAdv_cl hσ.1 hM,
    ?_, ?_, ?_⟩
  · simpa only [regretU_cl] using hm
  · simpa only [regretU_cl] using hnn
  · simpa only [regretU_cl] using hge

/-- **The growing lower bound against losses fixed in advance, for the programs of the oracle machine, in the objects
of `TheoremUnified`** (`TheoremGrowFixedProg`, StatementV25.lean). -/
theorem theoremGrowFixedProg : TheoremGrowFixedProg :=
  growFixedProg_of_growFixed theoremGrowFixed

end AdversarialBco.Grow
