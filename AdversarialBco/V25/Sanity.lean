/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.StatementV25
public import AdversarialBco.Matched.Sanity
public import AdversarialBco.UW.ToUnified

@[expose] public section

/-!
# Sanity checks of StatementV25.lean

The witnesses of the hypotheses and definitions added by StatementV25.lean, next to `lowerU_hyps_satisfiable`,
`progU_hyps_satisfiable` (UnifiedLower/Sanity.lean), `growG_hyps_satisfiable`, `matched_hyps_satisfiable`,
`growGProg_matched_hyps_satisfiable`, `matched_exceeds_flat` (Matched/Sanity.lean) and
`minimaxQ_high_hyps_satisfiable` (LowerDeltaQ/Sanity.lean), which apply unchanged; and the implications that the
docstring of StatementV25.lean states between the new statements and the frozen ones.

* `stratsFixed_subset`: a strategy with losses fixed in advance is one of `StratsLowU`.
* `halfStrat_mem_fixed`, `stratsFixed_nonempty`: the constant loss `1/2` has losses fixed in advance; `StratsFixed` is
  not empty on any body of `BodyU`.
* `lowerFixed_zero`, `progFixed_zero`: at the threshold `0`, with probability `1`, `LowerProbFixed` holds for every
  learner and `ProgProbFixed` for every program, against the constant loss `1/2`; the content is in the constants.
* `lowerMain_a_hyps_satisfiable`: the hypotheses of clause (a) of `TheoremLowerMain` hold at `d = 4·10^6`,
  `n = d^10`, `δ = 2^{-d^4}`, with `log (1/δ) ≥ 60`.
* `lowerMain_hyps_satisfiable`: every hypothesis of `TheoremLowerMain` and of its clause (a) holds at that point, with
  the closed unit ball about `0` and the constant learner on `Unit` of `lowerU_hyps_satisfiable`.
* `lowerMainProg_a_hyps_satisfiable`: every hypothesis of `TheoremLowerMainProg` and of its clause (a) at `δ' = δ`
  holds at that point, with the unit ball about `0`, a weak membership oracle and the three-instruction program of
  `progU_hyps_satisfiable`.
* `growG_of_growFixed`, `growGProg_of_growFixedProg`: `TheoremGrowFixed` and `TheoremGrowFixedProg` imply
  `TheoremGrowG` and `TheoremGrowGProg`.
* `minimaxMatched_of_twoSided`, `minimaxQ_of_twoSided`: `TheoremMinimaxTwoSided` implies `TheoremMinimaxMatched` and
  `TheoremMinimaxQ`, the latter at the constant `2 max(C, 0)` (`UW.thrUW_le`).
-/

open MeasureTheory ProbabilityTheory

namespace AdversarialBco.V25.V25Sanity

open BitRAM BitRAMO Unified UnifiedLower UnifiedLower.LowerSanity Fixed Minimax Matched Matched.MatchedSanity
open RealRAM (Strategy)
open Lower (Learner IsLearnerAd regretAd)

/-! ## Losses fixed in advance -/

/-- A strategy with losses fixed in advance is a strategy of `StratsLowU`. -/
theorem stratsFixed_subset {d : ℕ} (K : Set (E d)) (n : ℕ) (r0 : ℝ) : StratsFixed K n r0 ⊆ StratsLowU K n r0 :=
  fun _ h => h.1

/-- The constant loss `1/2` has losses fixed in advance: it lies in `StratsFixed K n r0` on every convex `K`, at
every inner radius `r0 > 0`. -/
theorem halfStrat_mem_fixed {d : ℕ} {K : Set (E d)} (hK : Convex ℝ K) (n : ℕ) {r0 : ℝ} (hr0 : 0 < r0) :
    halfStrat d ∈ StratsFixed K n r0 :=
  ⟨halfStrat_mem hK n hr0, fun _ _ _ _ _ _ => rfl⟩

/-- On every body of `BodyU`, for every `n`, there is a strategy with losses fixed in advance. -/
theorem stratsFixed_nonempty {d : ℕ} {K : Set (E d)} {a : E d} {r0 R0 : ℝ} (hb : BodyU K a r0 R0) (n : ℕ) :
    (StratsFixed K n r0).Nonempty :=
  ⟨halfStrat d, halfStrat_mem_fixed hb.2.2.2.1 n hb.1⟩

/-- `LowerProbFixed` holds at the threshold `0` with probability `1` for every learner on a convex nonempty `K` and
every `r0 > 0`: against the constant loss `1/2` the regret is `0`. -/
theorem lowerFixed_zero {d : ℕ} {K : Set (E d)} (hK : Convex ℝ K) (hne : K.Nonempty) (n : ℕ) {r0 : ℝ}
    (hr0 : 0 < r0) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (pol : Learner Ω d) :
    LowerProbFixed K n r0 μ pol 0 1 := by
  have h0' : ∀ ω, regretAd K (halfStrat d) (fun t => pol t ω) n = 0 := fun _ => regretPts_const hne _ _ _
  have h0 : (fun ω => regretAd K (halfStrat d) (fun t => pol t ω) n) = fun _ => 0 := funext h0'
  refine ⟨halfStrat d, halfStrat_mem_fixed hK n hr0, ?_, fun ω => (h0' ω).ge, ?_⟩
  · rw [h0]; exact measurable_const
  · simp [h0']

/-- `ProgProbFixed` holds at the threshold `0` with probability `1` for every program, on a convex nonempty `K`, every
`r0 > 0` and all windows: the constant loss `1/2` in closed loop with the program, with the noise `0`, is an
environment of `TheoremUnified` on the coin space, and the regret against it is `0`. -/
theorem progFixed_zero {d : ℕ} (P : List InstrO) {K : Set (E d)} (hK : Convex ℝ K) (hne : K.Nonempty)
    (orc : (Fin d → ℚ) → ℕ → Bool) (s0 : State d) (n : ℕ) {r0 : ℝ} (hr0 : 0 < r0) (D D' : ℕ → ℕ) :
    ProgProbFixed P K orc s0 n r0 D D' 0 1 := by
  have hcl : ClosedLoop P s0 orc n (halfStrat d) (fun _ _ _ => 1 / 2) := fun _ _ _ => rfl
  have hN := noisyAdv_const hK n D D' (c := 1 / 2) (by norm_num) (by norm_num)
  have h0' : ∀ cs, regretU P K n s0 (envWorld orc id (fun _ _ _ => (1 / 2 : ℝ)) (fun _ _ => 0) cs) = 0 :=
    fun _ => regretPts_const hne _ _ _
  have h0 : (fun cs => regretU P K n s0 (envWorld orc id (fun _ _ _ => (1 / 2 : ℝ)) (fun _ _ => 0) cs)) =
      fun _ => 0 := funext h0'
  refine ⟨halfStrat d, fun _ _ _ => 1 / 2, halfStrat_mem_fixed hK n hr0, hcl, hN, ?_, fun cs => (h0' cs).ge, ?_⟩
  · rw [h0]; exact measurable_const
  · simp [regretU, regretPts_const hne, envWorld]

/-! ## The hypotheses of clause (a) of `TheoremLowerMain` and `TheoremLowerMainProg` -/

/-- The hypotheses of clause (a) of `TheoremLowerMain` hold together at `d = 4·10^6`, `n = d^10`, `δ = 2^{-d^4}`,
with `log (1/δ) = d^4 log 2 ≥ 60`, so that the `δ` term is read there. -/
theorem lowerMain_a_hyps_satisfiable :
    ∃ (d n : ℕ) (δ : ℝ), 1 ≤ d ∧ 1 ≤ n ∧ 0 < δ ∧ δ < 1 / 2 ∧ 4000000 ≤ d ∧ d ^ 10 ≤ n ∧
      Real.log (1 / δ) ≤ n / (d : ℝ) ^ 6 ∧ 60 ≤ Real.log (1 / δ) := by
  obtain ⟨h60, -, hw⟩ := growG_arith
  obtain ⟨hpos, hhalf⟩ := matched_window_arith (4000000 ^ 4) (Nat.le_self_pow (by norm_num) _ |>.trans' (by norm_num))
  refine ⟨4000000, 4000000 ^ 10, (1 / 2 : ℝ) ^ (4000000 ^ 4), by norm_num, Nat.one_le_pow _ _ (by norm_num), hpos,
    hhalf, le_rfl, le_rfl, ?_, ?_⟩
  · rw [log_one_div_half_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]; exact hw
  · rw [log_one_div_half_pow, Nat.cast_pow, Nat.cast_ofNat]; exact h60

/-- Every hypothesis of `TheoremLowerMain` and of its clause (a) holds at one point: `d = 4·10^6`, `n = d^10`,
`δ = 2^{-d^4}` (with `log (1/δ) ≥ 60`), the closed unit ball about `0` (`r0 = R0 = 1`), a body of `BodyU`, and the
constant learner `0` on `Unit` with the Dirac measure. -/
theorem lowerMain_hyps_satisfiable :
    ∃ (d n : ℕ) (a : E d) (r0 R0 : ℝ) (K : Set (E d)) (δ : ℝ),
      1 ≤ d ∧ 1 ≤ n ∧ BodyU K a r0 R0 ∧ IsProbabilityMeasure (Measure.dirac ()) ∧
      IsLearnerAd K n (fun _ _ _ _ => 0 : Learner Unit d) ∧
      0 < δ ∧ δ < 1 / 2 ∧ 4000000 ≤ d ∧ d ^ 10 ≤ n ∧ Real.log (1 / δ) ≤ n / (d : ℝ) ^ 6 ∧
      60 ≤ Real.log (1 / δ) := by
  obtain ⟨d, n, δ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := lowerMain_a_hyps_satisfiable
  obtain ⟨hb, hμ, hl⟩ := lowerU_hyps_satisfiable d n
  exact ⟨d, n, 0, 1, 1, _, δ, h1, h2, hb, hμ, hl, h3, h4, h5, h6, h7, h8⟩

/-- Every hypothesis of `TheoremLowerMainProg` and of its clause (a) at `δ' = δ` holds at one point: `d = 4·10^6`,
`n = d^10`, the rational `δ = 2^{-d^4}`, the closed unit ball about the rational centre `0` (`r0 = R0 = 1`) with a weak
membership oracle, and the three-instruction program of `progU_hyps_satisfiable`, which meets `MachineOK` with the
windows `D = D' = 0` and some budget `B`; there `log (1/δ) ≥ 60`. -/
theorem lowerMainProg_a_hyps_satisfiable :
    ∃ (d n : ℕ) (δ r0 R0 : ℚ) (a : Fin d → ℚ) (K : Set (E d)) (orc : (Fin d → ℚ) → ℕ → Bool) (P : List InstrO)
      (B : ℝ) (D D' : ℕ → ℕ),
      1 ≤ d ∧ 1 ≤ n ∧ 0 < δ ∧ δ < 1 ∧ 0 < r0 ∧ r0 ≤ R0 ∧ IsCompact K ∧ Convex ℝ K ∧
      Metric.closedBall (toE a) (r0 : ℝ) ⊆ K ∧ K ⊆ Metric.closedBall (toE a) (R0 : ℝ) ∧
      WeakMemOracle K orc ∧ MachineOK P K orc (initU d n δ r0 R0 a) n B D D' ∧
      (0 : ℝ) < δ ∧ (δ : ℝ) < 1 / 2 ∧ 4000000 ≤ d ∧ d ^ 10 ≤ n ∧ Real.log (1 / (δ : ℝ)) ≤ n / (d : ℝ) ^ 6 ∧
      60 ≤ Real.log (1 / (δ : ℝ)) := by
  obtain ⟨d, n, δ, r0, R0, a, K, orc, P, B, D, D', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    -, h17, h18, h19⟩ := growGProg_matched_hyps_satisfiable
  exact ⟨d, n, δ, r0, R0, a, K, orc, P, B, D, D', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h18, h14,
    h17, h19, h15⟩

/-! ## The implications between the statements -/

/-- `TheoremGrowFixed` implies `TheoremGrowG`: a strategy with losses fixed in advance is one of `StratsLowU`. -/
theorem growG_of_growFixed (h : TheoremGrowFixed) : TheoremGrowG := by
  intro d hd n hn a r0 R0 K hb Ω _ μ hμ pol hpol δ hδ hd4 hℓ hw
  obtain ⟨p, hp, σ, hσ, hrest⟩ := h d hd n hn a r0 R0 K hb Ω _ μ hμ pol hpol δ hδ hd4 hℓ hw
  exact ⟨p, hp, σ, hσ.1, hrest⟩

/-- `TheoremGrowFixedProg` implies `TheoremGrowGProg`. -/
theorem growGProg_of_growFixedProg (h : TheoremGrowFixedProg) : TheoremGrowGProg := by
  intro P d hd n hn δ r0 R0 hδ0 hδ1 hr0 hr0R a K hKc hKv hK1 hK2 orc horc B D D' hM δ' h0 h1 h2 h3
  obtain ⟨p, hp, σ, loss, hσ, hrest⟩ :=
    h P d hd n hn δ r0 R0 hδ0 hδ1 hr0 hr0R a K hKc hKv hK1 hK2 orc horc B D D' hM δ' h0 h1 h2 h3
  exact ⟨p, hp, σ, loss, hσ.1, hrest⟩

/-- `TheoremMinimaxTwoSided` implies `TheoremMinimaxMatched`: drop the clause for `δ < 1/2` of `TheoremMinimaxQ`. -/
theorem minimaxMatched_of_twoSided (h : TheoremMinimaxTwoSided) : TheoremMinimaxMatched := by
  obtain ⟨C, C', k, h⟩ := h
  refine ⟨C, C', k, fun d hd n hn δ r0 R0 hδ0 hδ1 hr0 hr0R a K hK hc hb1 hb2 orc horc => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h d hd n hn δ r0 R0 hδ0 hδ1 hr0 hr0R a K hK hc hb1 hb2 orc horc
  refine ⟨h1, h2, h3, h4, h5, h6, fun hd4 hn10 => ?_⟩
  obtain ⟨hm, -, hmt, hi⟩ := h7 hd4 hn10
  exact ⟨hm, hmt, hi⟩

/-- `TheoremMinimaxTwoSided` implies `TheoremMinimaxQ`, at the constant `2 max(C, 0)`: the upper threshold
`C (d^{3/2} √n log^5(2dn) + d √(n log(2/δ)) log^{9/2}(2dn))` is at most `2 max(C, 0) d^{3/2} √n log^5(2dn/δ)`
(`UW.thrUW_le`); the cost bound and the lower clauses are the same, the matched clause is dropped. -/
theorem minimaxQ_of_twoSided (h : TheoremMinimaxTwoSided) : TheoremMinimaxQ := by
  obtain ⟨C, C', k, h⟩ := h
  refine ⟨2 * max C 0, C', k, fun d hd n hn δ r0 R0 hδ0 hδ1 hr0 hr0R a K hK hc hb1 hb2 orc horc => ?_⟩
  obtain ⟨⟨ℓ, hℓ, hm, hq⟩, h2, h3, h4, h5, h6, h7⟩ :=
    h d hd n hn δ r0 R0 hδ0 hδ1 hr0 hr0R a K hK hc hb1 hb2 orc horc
  have hδ0' : (0 : ℝ) < δ := by exact_mod_cast hδ0
  have hδ1' : (δ : ℝ) < 1 := by exact_mod_cast hδ1
  have hthr : C * ((d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt n * Real.log (2 * d * n) ^ 5 +
        d * Real.sqrt (n * Real.log (2 / (δ : ℝ))) * Real.log (2 * d * n) ^ (9 / 2 : ℝ)) ≤
      2 * max C 0 * (d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt n * Real.log (2 * d * n / (δ : ℝ)) ^ 5 :=
    calc _ ≤ max C 0 * ((d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt n * Real.log (2 * d * n) ^ 5 +
          d * Real.sqrt (n * Real.log (2 / (δ : ℝ))) * Real.log (2 * d * n) ^ (9 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (UW.thrUW_nonneg hd hn _)
      _ ≤ max C 0 * (2 * ((d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt n * Real.log (2 * d * n / (δ : ℝ)) ^ 5)) :=
          mul_le_mul_of_nonneg_left (UW.thrUW_le hd hn hδ0' hδ1') (le_max_right _ _)
      _ = _ := by ring
  refine ⟨⟨ℓ, hℓ, fun v hv => (hm v hv).trans (add_le_add hthr le_rfl), fun v hv => (hq v hv).trans hthr⟩, h2,
    h3.trans (add_le_add hthr le_rfl), h4, h5.trans hthr, h6, fun hd4 hn10 => ?_⟩
  obtain ⟨hm', hflat, -, hi⟩ := h7 hd4 hn10
  exact ⟨hm', hflat, hi⟩

end AdversarialBco.V25.V25Sanity
