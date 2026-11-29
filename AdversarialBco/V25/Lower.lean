/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.V25.Grow
public import AdversarialBco.LowerDeltaQ.Statement
public import AdversarialBco.Matched.Arith

@[expose] public section

/-!
# The lower bound on every learner (`TheoremLowerMain`, `TheoremLowerMainProg`)

With `X = d^{3/2} √n / log d` and `Y = d √(n log(1/δ)) / (log d √(log n))`, for one learner at a time:

* `lowerMain_of`: clause (a) of `TheoremLowerUDQ` at the failure `1/2` (its range hypotheses hold for every
  `d ≥ 4·10^6`, `range_half`) gives a strategy with `P(Reg_n ≥ 7.42·10^-9 X) ≥ 1/2 > δ` (`three_halves_half`); if
  `log (1/δ) ≥ 60`, `TheoremGrowFixed` gives a strategy with `P(Reg_n ≥ 8·10^-6 Y) > δ`. By `matched_combine`,
  `7·10^-9 (X + Y)` is at most the larger of the two thresholds (at most the first when `log (1/δ) < 60`, `small_ell`),
  and the strategy of the larger one is the strategy of clause (a). Clauses (b) and (c) are those of
  `TheoremLowerUDQ`.
* `lowerMainProg_of_lowerMain`: `TheoremLowerMainProg` from `TheoremLowerMain`, as `progUDQ_of_lowerUDQ`.
* `theoremLowerMain`, `theoremLowerMainProg`.
-/

open MeasureTheory ProbabilityTheory

namespace AdversarialBco

open UnifiedLower Minimax Matched Fixed
open RealRAM (Strategy)
open Lower (Learner IsLearnerAd regretAd)

namespace V25

/-- `LowerProbNN` is monotone: a lower threshold and a lower probability. -/
theorem lowerProbNN_mono {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {K : Set (E d)} {n : ℕ} {r0 : ℝ} {μ : Measure Ω}
    {pol : Learner Ω d} {c c' : ℝ} {p p' : ENNReal} (h : LowerProbNN K n r0 μ pol c p) (hc : c' ≤ c) (hp : p' ≤ p) :
    LowerProbNN K n r0 μ pol c' p' := by
  obtain ⟨σ, hσ, hm, hnn, hge⟩ := h
  exact ⟨σ, hσ, hm, hnn, hp.trans (hge.trans (measure_mono fun ω hω => le_trans hc hω))⟩

/-- `LowerProbFixed` gives `LowerProbNN`: a strategy with losses fixed in advance is one of `StratsLowU`. -/
theorem lowerProbNN_of_fixed {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {K : Set (E d)} {n : ℕ} {r0 : ℝ}
    {μ : Measure Ω} {pol : Learner Ω d} {c : ℝ} {p : ENNReal} (h : LowerProbFixed K n r0 μ pol c p) :
    LowerProbNN K n r0 μ pol c p := by
  obtain ⟨σ, hσ, hrest⟩ := h
  exact ⟨σ, hσ.1, hrest⟩

/-- **The lower bound on every learner from `TheoremLowerUDQ` and `TheoremGrowFixed`.** -/
theorem lowerMain_of (hL : TheoremLowerUDQ) (hG : TheoremGrowFixed) : TheoremLowerMain := by
  intro d hd n hn a r0 R0 K hb Ω _ μ hμ pol hpol
  obtain ⟨hpa, hmb, hcm, hcp⟩ := hL d hd n hn a r0 R0 K hb Ω _ μ hμ pol hpol
  refine ⟨fun δ hδ0 hδ hd4 hn10 hw => ?_, hmb, hcm, hcp⟩
  have hld : 0 < Real.log d := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  have hd0 : (0 : ℝ) < (d : ℝ) ^ 6 := by positivity
  have hsl := one_le_sqrt_log d n hd4 hn10
  have hΛ : 0 ≤ (d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt n / Real.log d := by positivity
  -- the strategy of the flat term: clause (a) of `TheoremLowerUDQ` at the failure `1/2`
  obtain ⟨hr1, hr2⟩ := range_half d hd4
  have hthr : 742 / 10 ^ 11 * (d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt n / Real.log d ≤
      21 / 10 ^ 9 * min (1 / 2 : ℝ) (1 / 2) ^ (3 / 2 : ℝ) * (d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt n / Real.log d := by
    rw [min_self]
    have h := mul_le_mul_of_nonneg_right three_halves_half hΛ
    simpa only [mul_div_assoc, mul_assoc] using h
  have hF : LowerProbNN K n r0 μ pol (742 / 10 ^ 11 * (d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt n / Real.log d)
      (ENNReal.ofReal (1 - 1 / 2)) :=
    lowerProbNN_mono (hpa (1 / 2) (by norm_num) (by norm_num) hd4 hn10 hr1 hr2) hthr le_rfl
  have hhalf : ENNReal.ofReal δ < ENNReal.ofReal (1 - 1 / 2) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)
  -- the combination
  have hcomb := fun (V : ℝ) h1 h2 h3 => matched_combine (ℓ := Real.log (1 / δ)) (V := V)
    (Lam := (d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt n) (Y := (d : ℝ) * Real.sqrt (n * Real.log (1 / δ)))
    (by positivity) (by positivity) hld hsl h1 h2 h3
  have hflat : 742 / 10 ^ 11 * ((d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt n) / Real.log d =
      742 / 10 ^ 11 * (d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt n / Real.log d := by rw [← mul_assoc]
  have hgrow : 8 / 10 ^ 6 * ((d : ℝ) * Real.sqrt (n * Real.log (1 / δ))) / (Real.log d * Real.sqrt (Real.log n)) =
      8 / 10 ^ 6 * d * Real.sqrt (n * Real.log (1 / δ)) / (Real.log d * Real.sqrt (Real.log n)) := by
    rw [← mul_assoc]
  rcases le_or_gt 60 (Real.log (1 / δ)) with hl | hl
  · have hw' : (d : ℝ) ^ 6 * Real.log (1 / δ) ≤ n := by
      rw [le_div_iff₀ hd0] at hw; linarith
    obtain ⟨p, hp, hGp⟩ := hG d hd n hn a r0 R0 K hb Ω _ μ hμ pol hpol δ hδ0 hd4 hl hw'
    have hT := hcomb (max (742 / 10 ^ 11 * (d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt n / Real.log d)
        (8 / 10 ^ 6 * d * Real.sqrt (n * Real.log (1 / δ)) / (Real.log d * Real.sqrt (Real.log n))))
      (by rw [hflat]; exact le_max_left _ _) (fun _ => by rw [hgrow]; exact le_max_right _ _)
      (fun h => absurd hl (not_le.2 h))
    rcases le_total (8 / 10 ^ 6 * d * Real.sqrt (n * Real.log (1 / δ)) / (Real.log d * Real.sqrt (Real.log n)))
        (742 / 10 ^ 11 * (d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt n / Real.log d) with hGF | hFG
    · rw [max_eq_left hGF] at hT
      exact ⟨_, hhalf, lowerProbNN_mono hF hT le_rfl⟩
    · rw [max_eq_right hFG] at hT
      exact ⟨p, hp, lowerProbNN_mono (lowerProbNN_of_fixed hGp) hT le_rfl⟩
  · have hT := hcomb (742 / 10 ^ 11 * (d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt n / Real.log d) hflat.le
      (fun h => absurd h (not_le.2 hl)) (fun _ => small_ell d n _ hd4 hl)
    exact ⟨_, hhalf, lowerProbNN_mono hF hT le_rfl⟩

open BitRAM BitRAMO Unified UnifiedLower.Prog UnifiedLower.LowerSanity in
/-- `TheoremLowerMainProg` from `TheoremLowerMain`, as `TheoremLowerUDProgQ` from `TheoremLowerUDQ`
(`progUDQ_of_lowerUDQ`): the learner of a program that meets `MachineOK` meets the strategies of `TheoremLowerMain`,
whose closed loops with the program are environments of `TheoremUnified` with the program's windows and the noise `0`,
and the regrets agree coin sequence by coin sequence. -/
theorem lowerMainProg_of_lowerMain (hL : TheoremLowerMain) : TheoremLowerMainProg := by
  intro P d hd n hn δ r0 R0 hδ0 hδ1 hr0 hr0R a K hKc hKv hK1 hK2 orc _ B D D' hM
  have hs0 : (initU d n δ r0 R0 a).rounds = 0 := rfl
  have hb := bodyU_of_unified hr0 hr0R a hKc hKv hK1 hK2
  have hpol := progLearner_isLearner hKv hM hs0
  obtain ⟨hpa, hmb, hcm, hcp⟩ := hL d hd n hn (toE a) r0 R0 K hb (ℕ → Bool) _ coinStream inferInstance
    (progLearner P (initU d n δ r0 R0 a) orc) hpol
  have mean : ∀ c, LowerMean K n r0 coinStream (progLearner P (initU d n δ r0 R0 a) orc) c →
      ProgMean P K orc (initU d n δ r0 R0 a) n r0 D D' c := by
    rintro c ⟨σ, hσ, hint, hge⟩
    refine ⟨σ, clLoss P (initU d n δ r0 R0 a) orc σ, hσ, closedLoop_cl _ _ _ _ hσ, noisyAdv_cl hσ hM, ?_, ?_⟩
    · simpa only [regretU_cl] using hint
    · simpa only [regretU_cl] using hge
  have prob : ∀ c p, LowerProb K n r0 coinStream (progLearner P (initU d n δ r0 R0 a) orc) c p →
      ProgProb P K orc (initU d n δ r0 R0 a) n r0 D D' c p := by
    rintro c p ⟨σ, hσ, hm, hge⟩
    refine ⟨σ, clLoss P (initU d n δ r0 R0 a) orc σ, hσ, closedLoop_cl _ _ _ _ hσ, noisyAdv_cl hσ hM, ?_, ?_⟩
    · simpa only [regretU_cl] using hm
    · simpa only [regretU_cl] using hge
  have probNN : ∀ c p, LowerProbNN K n r0 coinStream (progLearner P (initU d n δ r0 R0 a) orc) c p →
      ProgProbNN P K orc (initU d n δ r0 R0 a) n r0 D D' c p := by
    rintro c p ⟨σ, hσ, hm, hnn, hge⟩
    refine ⟨σ, clLoss P (initU d n δ r0 R0 a) orc σ, hσ, closedLoop_cl _ _ _ _ hσ, noisyAdv_cl hσ hM, ?_, ?_, ?_⟩
    · simpa only [regretU_cl] using hm
    · simpa only [regretU_cl] using hnn
    · simpa only [regretU_cl] using hge
  refine ⟨fun δ' h0 h1 h2 h3 hw => ?_, fun h1 h2 => mean _ (hmb h1 h2), mean _ hcm, prob _ _ hcp⟩
  obtain ⟨p, hp, h⟩ := hpa δ' h0 h1 h2 h3 hw
  exact ⟨p, hp, probNN _ _ h⟩

end V25

/-- **The lower bound on every learner** (`TheoremLowerMain`, StatementV25.lean). -/
theorem theoremLowerMain : TheoremLowerMain :=
  V25.lowerMain_of LowerDeltaQ.theoremLowerUDQ Grow.theoremGrowFixed

/-- **The lower bound on every program of the oracle machine, in the objects of `TheoremUnified`**
(`TheoremLowerMainProg`, StatementV25.lean). -/
theorem theoremLowerMainProg : TheoremLowerMainProg :=
  V25.lowerMainProg_of_lowerMain theoremLowerMain

end AdversarialBco
