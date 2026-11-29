/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.V25.Lower
public import AdversarialBco.Matched.Lower
public import AdversarialBco.Matched.Upper
public import AdversarialBco.UW.Main

@[expose] public section

/-!
# The minimax theorem, two-sided (`TheoremMinimaxTwoSided`)

`theoremMinimaxTwoSided_of : TheoremUW → TheoremLowerUDProgQ → TheoremLowerMainProg → TheoremMinimaxTwoSided`:

* the upper bounds and the learner within cost and space `C' (d log(2dn/δ) S)^k`: `minimax_upper_of_UW`
  (Matched/Upper.lean);
* `√n / (4 √3) ≤ V⁺(G)`: `minimax_lower_small_of_lowerUDQ`, clause (c) of `TheoremLowerUDProgQ`;
* `3.71·10^-9 d^{3/2} √n / log d ≤ V⁺(G)` and `7.42·10^-9 d^{3/2} √n / log d ≤ V_δ(G)` for `δ < 1/2`:
  `minimax_lower_of_lowerUDQ`, clause (a) of `TheoremLowerUDProgQ` at the failure `1/2`;
* the matched clause: `minimax_matched_of_lowerMain`, clause (a) of `TheoremLowerMainProg` at `δ' = δ`, with
  probability more than `δ` for every learner;
* the clause for `δ ≥ 1/2`: `minimax_lower_high_of_lowerUDQ`, clause (a) of `TheoremLowerUDProgQ` at the failure
  `(1 - δ)/2`.

`theoremMinimaxTwoSided` applies it to `UW.theoremUW`, `LowerDeltaQ.theoremLowerUDProgQ` and `theoremLowerMainProg`.
-/

namespace AdversarialBco

open BitRAM BitRAMO Unified UnifiedLower Minimax Matched

namespace V25

/-- **The matched clause from the lower bound on every program.** For `d ≥ 4·10^6`, `n ≥ d^10`, `δ < 1/2` and
`log (1/δ) ≤ n / d^6`: clause (a) of `TheoremLowerMainProg` at `δ' = δ` gives every learner an environment with
`P(Reg_n ≥ 7·10^-9 (d^{3/2} √n / log d + d √(n log(1/δ)) / (log d √(log n)))) > δ`, so `V_δ(G)` is at least that
threshold. -/
theorem minimax_matched_of_lowerMain (hM : TheoremLowerMainProg) {d : ℕ} (hd : 4000000 ≤ d) {n : ℕ}
    (hn : d ^ 10 ≤ n) {δ r0 R0 : ℚ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hr0 : 0 < r0) (hr0R : r0 ≤ R0) (a : Fin d → ℚ)
    {K : Set (E d)} (hK : IsCompact K) (hc : Convex ℝ K) (hb1 : Metric.closedBall (toE a) (r0 : ℝ) ⊆ K)
    (hb2 : K ⊆ Metric.closedBall (toE a) (R0 : ℝ)) {orc : (Fin d → ℚ) → ℕ → Bool} (horc : WeakMemOracle K orc)
    (hLne : (Learners K orc (initU d n δ r0 R0 a) n).Nonempty) (hδ : (δ : ℝ) < 1 / 2)
    (hw : Real.log (1 / (δ : ℝ)) ≤ n / (d : ℝ) ^ 6) :
    7 / 10 ^ 9 * ((d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt n / Real.log d +
        d * Real.sqrt (n * Real.log (1 / (δ : ℝ))) / (Real.log d * Real.sqrt (Real.log n))) ≤
      valQuant d n δ r0 R0 a K orc δ := by
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by omega)) hn
  have hδ0' : (0 : ℝ) < δ := by exact_mod_cast hδ0
  have hδ1' : (δ : ℝ) < 1 := by exact_mod_cast hδ1
  refine le_valQuant_of hLne (body_nonempty hr0 hb1) hδ1' fun ℓ hℓ => ?_
  obtain ⟨B, hB⟩ := hℓ
  obtain ⟨p, hδp, σ, loss, -, -, hN, -, -, hp⟩ :=
    (hM ℓ.prog d hd1 n hn1 δ r0 R0 hδ0 hδ1 hr0 hr0R a K hK hc hb1 hb2 orc horc B ℓ.D ℓ.D' hB).1 δ hδ0' hδ hd hn hw
  exact ⟨ℕ → Bool, inferInstance, coinStream, id, loss, fun _ _ => 0, hN, lt_of_lt_of_le hδp hp⟩

/-- **The minimax theorem, two-sided, from `TheoremUW`, `TheoremLowerUDProgQ` and `TheoremLowerMainProg`.** -/
theorem theoremMinimaxTwoSided_of (hU : TheoremUW) (hLD : TheoremLowerUDProgQ) (hM : TheoremLowerMainProg) :
    TheoremMinimaxTwoSided := by
  obtain ⟨C, C', k, -, h⟩ := minimax_upper_of_UW hU
  refine ⟨C, C', k, fun d hd n hn δ r0 R0 hδ0 hδ1 hr0 hr0R a K hK hc hb1 hb2 orc horc => ?_⟩
  obtain ⟨hne, h1, h2, h3, h4⟩ := h d hd n hn δ r0 R0 hδ0 hδ1 hr0 hr0R a K hK hc hb1 hb2 orc horc
  have hLne := learners_nonempty_of_UW hU d hd n hn δ r0 R0 hδ0 hδ1 hr0 hr0R a K hK hc hb1 hb2 orc horc
  refine ⟨hne, h1, h2, h3, h4,
    minimax_lower_small_of_lowerUDQ hLD hd hn hδ0 hδ1 hr0 hr0R a hK hc hb1 hb2 horc hLne, fun hd4 hn10 => ?_⟩
  obtain ⟨hMean, hflat⟩ := minimax_lower_of_lowerUDQ hLD hd4 hn10 hδ0 hδ1 hr0 hr0R a hK hc hb1 hb2 horc hLne
  exact ⟨le_of_eq_of_le (by ring) hMean, hflat, fun hδ hw =>
    minimax_matched_of_lowerMain hM hd4 hn10 hδ0 hδ1 hr0 hr0R a hK hc hb1 hb2 horc hLne hδ hw, fun _ hr1 hr2 =>
    minimax_lower_high_of_lowerUDQ hLD hd4 hn10 hδ0 hδ1 hr0 hr0R a hK hc hb1 hb2 horc hLne hr1 hr2⟩

end V25

/-- **The minimax theorem, two-sided** (`TheoremMinimaxTwoSided`, StatementV25.lean). -/
theorem theoremMinimaxTwoSided : TheoremMinimaxTwoSided :=
  V25.theoremMinimaxTwoSided_of UW.theoremUW LowerDeltaQ.theoremLowerUDProgQ theoremLowerMainProg

end AdversarialBco
