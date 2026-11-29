/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
-- Comparator challenge of config-v25.json: AdversarialBco/StatementV25.lean verbatim over the fourteenth and fifteenth
-- modules, its five theorems, their four implications to the theorems of StatementMatched.lean and
-- StatementMinimaxQ.lean and seventeen non-vacuity witnesses, each proved by `sorry` (code/formal-proof/challenges.sh).
-- Nothing imports this module; the warnings `declaration uses sorry` are expected.
module

public import AdversarialBco.ChallengeBase.StatementMatched
public import AdversarialBco.ChallengeBase.HalfStrat

@[expose] public section

/-!
# Statement: the lower bound on every learner, losses fixed in advance, the two-sided minimax theorem (release v2.5)

Claims over StatementMatched.lean, imported unchanged with StatementMinimaxQ.lean, StatementUW.lean,
StatementMinimax.lean and StatementUnifiedLower.lean below it; nothing is redefined (the bodies `BodyU`, the learners
`Learner` and `IsLearnerAd`, the regrets `regretAd` and `regretU`, the strategy class `StratsLowU`, `LowerProbNN`,
`ProgProbNN`, `LowerMean`, `ProgMean`, `LowerProb`, `ProgProb`, `MachineOK`, the game and its values are theirs).
Three new definitions and five claims:

* `StratsFixed K n r0`: the strategies of `StratsLowU K n r0` with losses fixed in advance, whose loss of each round
  `t < n` depends neither on the points played before `t` nor on the observations; `LowerProbFixed` and
  `ProgProbFixed`: `LowerProbNN` and `ProgProbNN` with a strategy of `StratsFixed` in place of `StratsLowU`;
* `TheoremGrowFixed`, `TheoremGrowFixedProg`: `TheoremGrowG` and `TheoremGrowGProg` word for word, the strategy with
  losses fixed in advance;
* `TheoremLowerMain`: for every learner on every body of `BodyU`, one strategy against which the `(1 - δ)`-quantile of
  the regret is at least `7·10^-9 (d^{3/2} n^{1/2} / log d + d (n log (1/δ))^{1/2} / (log d (log n)^{1/2}))`, with
  the mean bound and the `n^{1/2}` bounds of `TheoremLowerUDQ`;
* `TheoremLowerMainProg`: the same for the programs of the oracle machine, in the objects of `TheoremUnified`;
* `TheoremMinimaxTwoSided`: the minimax theorem of `TheoremMinimaxMatched` with the flat clause of `TheoremMinimaxQ`
  for `δ < 1/2` added, so that it implies both.

## Losses fixed in advance (`StratsFixed`, `TheoremGrowFixed`, `TheoremGrowFixedProg`)

A strategy `σ` gives, in round `t`, the loss `σ t x o : E d → ℝ` from the points `x` played before `t` and the
observations `o` (StatementConj1.lean, `RealRAM.Strategy`). A strategy of `StratsLowU` reads the points only. A
strategy of `StratsFixed` reads neither: `σ t x o = σ t x' o'` for every `t < n` and all histories, so the sequence
of its losses `f_0, ..., f_{n-1}` is fixed before the first round, an oblivious adversary. Nothing reads a round
`t ≥ n`. `StratsFixed K n r0 ⊆ StratsLowU K n r0` by definition, so `LowerProbFixed` implies `LowerProbNN` and
`ProgProbFixed` implies `ProgProbNN`, and `TheoremGrowFixed` and `TheoremGrowFixedProg` imply `TheoremGrowG` and
`TheoremGrowGProg` (AdversarialBco/V25/Sanity.lean, `growG_of_growFixed`, `growGProg_of_growFixedProg`).

The claim of `TheoremGrowFixed`: on every body of `BodyU` and for every measurable randomised learner, for
`d ≥ 4·10^6`, `log (1/δ) ≥ 60` and `n ≥ d^6 log (1/δ)`, a strategy with losses fixed in advance (in
`StratsFixed K n r0`) against which the regret is measurable, nonnegative at every seed and at least
`8·10^-6 d (n log (1/δ))^{1/2} / (log d (log n)^{1/2})` with probability strictly more than `δ`. The strategy of the
proof is that of `TheoremGrowG`, chosen before the game: its loss of round `t` is the constant `1/4`, plus the dent
of a tip `θ` on the sphere of radius `1/2` (the largest convex function below a fixed convex bowl about `0` that
vanishes at `θ`), plus a number that depends on `t` only (a clamped Gaussian value), the whole read through the
affine map that places the body in position. It reads neither the history nor the observations.
`TheoremGrowFixedProg` asks the same of every program that meets `MachineOK` on an input of `TheoremUnified`'s class,
as `TheoremGrowGProg` does: the closed loop of a strategy with losses fixed in advance with
the program, zero noise, on the program's coin space, an environment of `TheoremUnified` with the program's windows;
its losses do not depend on the coin sequence in the rounds `t < n`. Its failure probability `δ'` is a real parameter
apart from the confidence `δ` that the program reads.

## The lower bound on every learner (`TheoremLowerMain`, `TheoremLowerMainProg`)

On every body of `BodyU` and for every measurable randomised learner:

* (a) for `0 < δ < 1/2`, `d ≥ 4·10^6`, `n ≥ d^10` and `log (1/δ) ≤ n / d^6`, a strategy of `StratsLowU K n r0`
  against which the regret is measurable, nonnegative at every seed and at least
  `7·10^-9 (d^{3/2} n^{1/2} / log d + d (n log (1/δ))^{1/2} / (log d (log n)^{1/2}))` with probability strictly more
  than `δ` (`∃ p, ENNReal.ofReal δ < p ∧ LowerProbNN … p`, the strict tail that the quantile asks);
* (b) for `d ≥ 4·10^6` and `n ≥ d^10`, a strategy of the class against which the regret is integrable with mean at
  least `3.71·10^-9 d^{3/2} n^{1/2} / log d`, clause (b) of `TheoremLowerUDQ` word for word;
* (c) a strategy of the class with mean regret at least `n^{1/2} / (4 √3)`, and one with regret at least
  `n^{1/2} / (8 √3)` with probability at least `1/48`, clause (c) of `TheoremLowerUDQ` word for word.

`TheoremLowerMainProg` asks the same of every program that meets `MachineOK` on an input of `TheoremUnified`'s class,
with `ProgProbNN`, `ProgMean` and `ProgProb` in the form of `TheoremLowerUDProgQ`: a strategy in closed loop with the
program, zero noise, on the program's coin space, an environment of `TheoremUnified` with the program's windows. The
failure probability `δ'` of (a) is a real parameter apart from the confidence `δ` that the program reads; at `δ' = δ`
it is the form "with probability more than `δ`" that the quantile value reads.

**The constant `7·10^-9`.** Write `X = d^{3/2} n^{1/2} / log d` and
`Y = d (n log (1/δ))^{1/2} / (log d (log n)^{1/2})`, `a = 7.42·10^-9` and `b = 8·10^-6`. Clause (a) of
`TheoremLowerUDQ` at the failure `1/2` (both range hypotheses hold for every `d ≥ 4·10^6`) gives a strategy with
`P(Reg_n ≥ a X) ≥ 1/2 > δ`, since `2.1·10^-8 (1/2)^{3/2} = 7.4246·10^-9 ≥ a`. If `log (1/δ) ≥ 60`,
`TheoremGrowFixed` (its range `n ≥ d^6 log (1/δ)` is the hypothesis `log (1/δ) ≤ n / d^6`) gives a strategy with
`P(Reg_n ≥ b Y) > δ`. Since `7·10^-9 / a + 7·10^-9 / b = 0.94340 + 0.000875 < 1`,
`7·10^-9 (X + Y) ≤ max(a X, b Y)`, and the strategy of the larger of the two terms is the strategy of (a). If
`log (1/δ) < 60`, `Y ≤ d (n log (1/δ))^{1/2} / log d < (60/d)^{1/2} X ≤ 0.003873 X` (`(log n)^{1/2} ≥ 1`), so
`7·10^-9 (X + Y) ≤ 7.0272·10^-9 X ≤ a X`, the first strategy. The mean bound (b) is the probability `1/2` of the same
clause (a) of `TheoremLowerUDQ` read through the tail of a nonnegative regret: `1/2 · 7.42·10^-9 = 3.71·10^-9`.

The strategy of (a) is the one of the larger term: when it is that of `TheoremGrowFixed`, its losses are fixed in
advance; when it is that of `TheoremLowerUDQ`, it reads the past points. (a) claims the class `StratsLowU` only.

## The minimax claim, two-sided (`TheoremMinimaxTwoSided`)

The game, the learners, the payoffs and the values are those of StatementMinimax.lean (`Learners`, `LearnersB`,
`payoffs`, `valMean`, `valQuant`, `valMeanB`, `valQuantB`; their docstring applies unchanged). There are constants
`C`, `C'`, `k` such that for every input of `TheoremUnified`'s class (`d, n ≥ 1`, rationals `0 < δ < 1`,
`0 < r0 ≤ R0`, a rational centre `a`, a compact convex `K` with `B̄(a, r0) ⊆ K ⊆ B̄(a, R0)`, a weak membership oracle
of `K`), with the input size `S = sizeU δ r0 R0 a`:

* (attained) some learner within cost and space `C' (d log (2 d n / δ) S)^k` (in `LearnersB`) has every mean payoff
  at most `C (d^{3/2} n^{1/2} log^5 (2 d n) + d (n log (2/δ))^{1/2} log^{9/2} (2 d n)) + n δ` and every quantile
  payoff at most `C (d^{3/2} n^{1/2} log^5 (2 d n) + d (n log (2/δ))^{1/2} log^{9/2} (2 d n))`, against every
  environment with its windows;
* (upper) `V⁺(G) ≤ V⁺_B(G) ≤ C (d^{3/2} n^{1/2} log^5 (2 d n) + d (n log (2/δ))^{1/2} log^{9/2} (2 d n)) + n δ` and
  `V_δ(G) ≤ V_{δ,B}(G) ≤ C (d^{3/2} n^{1/2} log^5 (2 d n) + d (n log (2/δ))^{1/2} log^{9/2} (2 d n))`, at the cost
  and space bound `B = C' (d log (2 d n / δ) S)^k`;
* (lower, every `d` and `n`) `n^{1/2} / (4 √3) ≤ V⁺(G)`;
* (lower, `d ≥ 4·10^6` and `n ≥ d^10`) `3.71·10^-9 d^{3/2} n^{1/2} / log d ≤ V⁺(G)`;
* (lower, `d ≥ 4·10^6`, `n ≥ d^10` and `δ < 1/2`) `7.42·10^-9 d^{3/2} n^{1/2} / log d ≤ V_δ(G)`, the clause of
  `TheoremMinimaxQ` unchanged, with no hypothesis on the range of `δ`;
* (matched, `d ≥ 4·10^6`, `n ≥ d^10`, `δ < 1/2` and `log (1/δ) ≤ n / d^6`)
  `7·10^-9 (d^{3/2} n^{1/2} / log d + d (n log (1/δ))^{1/2} / (log d (log n)^{1/2})) ≤ V_δ(G)`, the clause of
  `TheoremMinimaxMatched` unchanged;
* (lower, `d ≥ 4·10^6`, `n ≥ d^10` and `δ ≥ 1/2`) `7.42·10^-9 (1 - δ)^{3/2} d^{3/2} n^{1/2} / log d ≤ V_δ(G)` under
  `((1 - δ)/2) d ≥ 1024 (120 log d + 68)` and `((1 - δ)/2)^{3/2} d ≥ 10 (120 log d + 68)`, the clause of
  `TheoremMinimaxQ` unchanged.

So on `d ≥ 4·10^6`, `n ≥ d^10`, `δ < 1/2` and `log (1/δ) ≤ n / d^6`, in the same variables on both sides:

  `7·10^-9 (d^{3/2} n^{1/2} / log d + d (n log (1/δ))^{1/2} / (log d (log n)^{1/2})) ≤ V_δ(G)
    ≤ C (d^{3/2} n^{1/2} log^5 (2 d n) + d (n log (2/δ))^{1/2} log^{9/2} (2 d n))`.

With `log (2/δ) ≤ 2 log (1/δ)` for `δ ≤ 1/2` and `log^{9/2} (2 d n) ≤ log^5 (2 d n)`, the two sides differ by at most
the factor `(√2 C / 7·10^-9) log^5 (2 d n) log d (log n)^{1/2}`, which does not depend on `δ`.

`TheoremMinimaxTwoSided` is `TheoremMinimaxMatched` word for word with the clause for `δ < 1/2` of `TheoremMinimaxQ`
added (AdversarialBco/V25/Sanity.lean, `minimaxMatched_of_twoSided`). It implies `TheoremMinimaxQ`
(`minimaxQ_of_twoSided`): the lower clauses are the same, the cost bound is the same, and the upper threshold of
`TheoremMinimaxQ` at the constant `2 max(C, 0)` is at least the one here (`UW.thrUW_le`, the comparison that gives
`TheoremUnified` from `TheoremUW`). The lower clauses come from `TheoremLowerUDProgQ` and `TheoremGrowFixedProg` (or
`TheoremLowerMainProg`), the upper ones from `TheoremUW`, as in `TheoremMinimaxMatched`.

## What is not claimed

* That the strategy of (a) of `TheoremLowerMain` has losses fixed in advance: only its `δ` term is claimed against
  losses fixed in advance (`TheoremGrowFixed`); the flat term `d^{3/2} n^{1/2} / log d` comes from a strategy that
  reads the past points.
* The form "with probability at least `1 - δ`" in (a): it is clause (a) of `TheoremLowerUDQ`, frozen and unchanged,
  with the threshold in `min(δ, 1/2)^{3/2}`.
* An identity between the minimax value and the maximin value (`inf sup = sup inf`): the theorem bounds the minimax
  values from both sides.
* The polylogarithmic factors in `d` and `n` are not claimed optimal; the constants are not claimed optimal.
* The rate `d^{3/2} n^{1/2}` for `d < 4·10^6` or `n < d^10`, as in StatementUnifiedLower.lean; for every `d` and `n`
  the mean value and the mean regret are bounded below at the rate `n^{1/2}` only.
* The noisy game: the lower bounds use the noise `0`, which `TheoremUnified`'s class contains.

## Non-vacuity (AdversarialBco/V25/Sanity.lean)

The structural hypotheses are those of the v2.3 theorems, satisfiable by `lowerU_hyps_satisfiable` and
`progU_hyps_satisfiable` (UnifiedLower/Sanity.lean); the hypotheses of `TheoremGrowFixed` and `TheoremGrowFixedProg`
are those of `TheoremGrowG` and `TheoremGrowGProg` (`growG_hyps_satisfiable`, `growGProg_matched_hyps_satisfiable`,
Matched/Sanity.lean); those of the clauses of `TheoremMinimaxTwoSided` are those of `TheoremMinimaxMatched` and
`TheoremMinimaxQ` (`matched_hyps_satisfiable`, Matched/Sanity.lean; `minimaxQ_high_hyps_satisfiable`,
LowerDeltaQ/Sanity.lean). Added here:

* `halfStrat_mem_fixed`, `stratsFixed_nonempty`: the constant loss `1/2` has losses fixed in advance and lies in
  `StratsFixed K n r0` on every body of `BodyU`, for every `n`;
* `lowerFixed_zero`, `progFixed_zero`: the conclusions of `LowerProbFixed` and `ProgProbFixed` are consistent and
  carry their content in the constants: at the threshold `0`, with probability `1`, against the constant loss `1/2`,
  they hold for every learner and for every program (the second with a closed-loop environment of `TheoremUnified`);
* `lowerMain_a_hyps_satisfiable`: the hypotheses of clause (a) of `TheoremLowerMain` hold at `d = 4·10^6`,
  `n = d^10`, `δ = 2^{-d^4}`, with `log (1/δ) = d^4 log 2 ≥ 60`, so that the `δ` term is read there;
  `lowerMain_hyps_satisfiable`: every hypothesis of `TheoremLowerMain` and of its clause (a) holds at that point,
  with the closed unit ball about `0` (`r0 = R0 = 1`) and the constant learner on `Unit` of
  `lowerU_hyps_satisfiable`;
* `lowerMainProg_a_hyps_satisfiable`: every hypothesis of `TheoremLowerMainProg` with its clause (a) at `δ' = δ` holds
  at one point: that point with the rational `δ = 2^{-d^4}`, the closed unit ball about the rational centre `0` with a
  weak membership oracle, and the three-instruction program of `progU_hyps_satisfiable`;
* the threshold of (a) at that point is more than `10^8` times `7.42·10^-9 d^{3/2} n^{1/2} / log d`
  (`matched_exceeds_flat`, Matched/Sanity.lean: the same expression at the rational `δ`), so (a) says more than the
  flat bound there.

## Junk values

`log d > 0` for `d ≥ 4·10^6`; `log n > 0` for `n ≥ d^10` and for `n ≥ 60 d^6`, so `(log n)^{1/2} > 0` and no
denominator is `0`. `log (1/δ)` is that of a positive number for `δ > 0` (`Real.log` takes `|x|`, so `0 < δ` is
written out); `δ < 1/2` gives `log (1/δ) > log 2 > 0`; `log (1/δ) ≥ 60` and `δ > 0` give `δ < 1`. `log (2 d n) > 0`
and `log (2/δ) > 0` as in StatementUW.lean. Every power `x ^ (3 / 2 : ℝ)` and `x ^ (9 / 2 : ℝ)` is `Real.rpow` at a
base `x > 0`. In `LowerProbFixed` and `ProgProbFixed` the measure of `{c ≤ Reg}` is asserted only next to the
measurability of the regret, as in `LowerProbNN` and `ProgProbNN`. The junk values of the values (`sSup`, `sInf` on
empty or unbounded sets) are excluded as in StatementMinimax.lean: the claim asserts a learner of `LearnersB` with
every payoff bounded and `V⁺(G) ≥ n^{1/2} / (4 √3) > 0`.
-/

open MeasureTheory ProbabilityTheory

namespace AdversarialBco

namespace Fixed

open BitRAM BitRAMO Unified UnifiedLower
open RealRAM (Strategy)
open Lower (Learner IsLearnerAd regretAd)

/-- The strategies with losses fixed in advance: those of `StratsLowU K n r0` whose loss of each round `t < n` does
not depend on the history, neither on the points played before `t` nor on the observations. -/
def StratsFixed {d : ℕ} (K : Set (E d)) (n : ℕ) (r0 : ℝ) : Set (Strategy d) :=
  {σ | σ ∈ StratsLowU K n r0 ∧ ∀ t < n, ∀ (x x' : Fin t → E d) (o o' : Fin t → ℝ), σ t x o = σ t x' o'}

/-- A strategy with losses fixed in advance (in `StratsFixed K n r0`) against which the regret of the learner
`(μ, pol)` in the noiseless game is measurable, nonnegative at every seed and at least `c` with probability at least
`p`. -/
def LowerProbFixed {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (K : Set (E d)) (n : ℕ) (r0 : ℝ) (μ : Measure Ω)
    (pol : Learner Ω d) (c : ℝ) (p : ENNReal) : Prop :=
  ∃ σ ∈ StratsFixed K n r0, Measurable (fun ω => regretAd K σ (fun t => pol t ω) n) ∧
    (∀ ω, 0 ≤ regretAd K σ (fun t => pol t ω) n) ∧ p ≤ μ {ω | c ≤ regretAd K σ (fun t => pol t ω) n}

/-- A strategy with losses fixed in advance (in `StratsFixed K n r0`) in closed loop with `P`, with the noise `0`, on
the program's coin space, which is an environment of `TheoremUnified` with the windows `D`, `D'` and against which the
regret `regretU` of `P` is measurable, nonnegative on every coin sequence and at least `c` with probability at least
`p`. -/
def ProgProbFixed {d : ℕ} (P : List InstrO) (K : Set (E d)) (orc : (Fin d → ℚ) → ℕ → Bool) (s0 : State d) (n : ℕ)
    (r0 : ℝ) (D D' : ℕ → ℕ) (c : ℝ) (p : ENNReal) : Prop :=
  ∃ (σ : Strategy d) (loss : ℕ → (ℕ → Bool) → E d → ℝ), σ ∈ StratsFixed K n r0 ∧ ClosedLoop P s0 orc n σ loss ∧
    NoisyAdv K n D D' coinStream id loss (fun _ _ => 0) ∧
    Measurable (fun cs => regretU P K n s0 (envWorld orc id loss (fun _ _ => 0) cs)) ∧
    (∀ cs, 0 ≤ regretU P K n s0 (envWorld orc id loss (fun _ _ => 0) cs)) ∧
    p ≤ coinStream {cs | c ≤ regretU P K n s0 (envWorld orc id loss (fun _ _ => 0) cs)}

end Fixed

open Lower UnifiedLower Fixed in
/-- **The lower bound against losses fixed in advance.** For every `d, n ≥ 1`, every compact convex `K` with
`B̄(a, r0) ⊆ K ⊆ B̄(a, R0)`, `0 < r0 ≤ R0`, every measurable randomised learner on `K`, and every `δ > 0` with
`d ≥ 4·10^6`, `log (1/δ) ≥ 60` and `n ≥ d^6 log (1/δ)`: a strategy with losses fixed in advance (in
`StratsFixed K n r0`) against which the regret is measurable, nonnegative and at least
`8·10^-6 d (n log (1/δ))^{1/2} / (log d (log n)^{1/2})` with probability more than `δ`. -/
def TheoremGrowFixed : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ n : ℕ, 1 ≤ n → ∀ (a : E d) (r0 R0 : ℝ) (K : Set (E d)), BodyU K a r0 R0 →
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ →
    ∀ pol : Learner Ω d, IsLearnerAd K n pol →
    ∀ δ : ℝ, 0 < δ → 4000000 ≤ d → 60 ≤ Real.log (1 / δ) → (d : ℝ) ^ 6 * Real.log (1 / δ) ≤ n →
      ∃ p : ENNReal, ENNReal.ofReal δ < p ∧
        LowerProbFixed K n r0 μ pol
          (8 / 10 ^ 6 * d * Real.sqrt (n * Real.log (1 / δ)) / (Real.log d * Real.sqrt (Real.log n))) p

open BitRAM BitRAMO Unified UnifiedLower Fixed in
/-- **The lower bound against losses fixed in advance, for the programs of the oracle machine, in the objects of
`TheoremUnified`.** For every program `P`, every input of `TheoremUnified`'s class and every weak membership oracle of
`K`, if `P` meets `MachineOK` with some bound `B` and windows `D`, `D'`, then for every `δ' > 0` with `d ≥ 4·10^6`,
`log (1/δ') ≥ 60` and `n ≥ d^6 log (1/δ')`: a strategy with losses fixed in advance (in `StratsFixed K n r0`) in
closed loop with `P` with the noise `0`, an environment of `TheoremUnified` with the windows `D`, `D'` on the
program's coin space, against which the regret `regretU` of `P` is measurable, nonnegative and at least
`8·10^-6 d (n log (1/δ'))^{1/2} / (log d (log n)^{1/2})` with probability more than `δ'`; the failure probability
`δ'` is a real parameter, apart from the confidence `δ` that the program reads. -/
def TheoremGrowFixedProg : Prop :=
  ∀ (P : List InstrO) (d : ℕ), 1 ≤ d → ∀ n : ℕ, 1 ≤ n → ∀ δ r0 R0 : ℚ, 0 < δ → δ < 1 → 0 < r0 → r0 ≤ R0 →
  ∀ (a : Fin d → ℚ) (K : Set (E d)), IsCompact K → Convex ℝ K →
    Metric.closedBall (toE a) (r0 : ℝ) ⊆ K → K ⊆ Metric.closedBall (toE a) (R0 : ℝ) →
  ∀ orc : (Fin d → ℚ) → ℕ → Bool, WeakMemOracle K orc →
  ∀ (B : ℝ) (D D' : ℕ → ℕ), MachineOK P K orc (initU d n δ r0 R0 a) n B D D' →
  ∀ δ' : ℝ, 0 < δ' → 4000000 ≤ d → 60 ≤ Real.log (1 / δ') → (d : ℝ) ^ 6 * Real.log (1 / δ') ≤ n →
    ∃ p : ENNReal, ENNReal.ofReal δ' < p ∧
      ProgProbFixed P K orc (initU d n δ r0 R0 a) n r0 D D'
        (8 / 10 ^ 6 * d * Real.sqrt (n * Real.log (1 / δ')) / (Real.log d * Real.sqrt (Real.log n))) p

open Lower UnifiedLower Minimax in
/-- **The lower bound on every learner.** For every `d, n ≥ 1`, every compact convex `K` with
`B̄(a, r0) ⊆ K ⊆ B̄(a, R0)`, `0 < r0 ≤ R0`, and every measurable randomised learner on `K`: (a) for `0 < δ < 1/2`,
`d ≥ 4·10^6`, `n ≥ d^10` and `log (1/δ) ≤ n / d^6`, a strategy of `StratsLowU K n r0` against which the regret is
measurable, nonnegative and at least `7·10^-9 (d^{3/2} √n / log d + d √(n log(1/δ)) / (log d √(log n)))` with
probability more than `δ`; (b) for `d ≥ 4·10^6` and `n ≥ d^10`, a strategy of the class with integrable regret of mean
at least `3.71·10^-9 d^{3/2} √n / log d`; (c) a strategy of the class with mean regret at least `√n / (4 √3)`, and one
with regret at least `√n / (8 √3)` with probability at least `1/48`. -/
def TheoremLowerMain : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ n : ℕ, 1 ≤ n → ∀ (a : E d) (r0 R0 : ℝ) (K : Set (E d)), BodyU K a r0 R0 →
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ →
    ∀ pol : Learner Ω d, IsLearnerAd K n pol →
      (∀ δ : ℝ, 0 < δ → δ < 1 / 2 → 4000000 ≤ d → d ^ 10 ≤ n → Real.log (1 / δ) ≤ n / (d : ℝ) ^ 6 →
        ∃ p : ENNReal, ENNReal.ofReal δ < p ∧
          LowerProbNN K n r0 μ pol
            (7 / 10 ^ 9 * ((d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt n / Real.log d +
              d * Real.sqrt (n * Real.log (1 / δ)) / (Real.log d * Real.sqrt (Real.log n)))) p) ∧
      (4000000 ≤ d → d ^ 10 ≤ n →
        LowerMean K n r0 μ pol (371 / 10 ^ 11 * (d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt n / Real.log d)) ∧
      LowerMean K n r0 μ pol (Real.sqrt n / (4 * Real.sqrt 3)) ∧
      LowerProb K n r0 μ pol (Real.sqrt n / (8 * Real.sqrt 3)) (1 / 48)

open BitRAM BitRAMO Unified UnifiedLower Minimax in
/-- **The lower bound on every program of the oracle machine, in the objects of `TheoremUnified`.** For every program
`P`, every input of `TheoremUnified`'s class and every weak membership oracle of `K`, if `P` meets `MachineOK` with some
bound `B` and windows `D`, `D'`, then, for each of the clauses (a), (b), (c) of `TheoremLowerMain`, a strategy of
`StratsLowU K n r0` in closed loop with `P` with the noise `0`, an environment of `TheoremUnified` with the windows
`D`, `D'` on the program's coin space, against which the regret `regretU` of `P` satisfies that clause; the failure
probability `δ'` of (a) is a real parameter, apart from the confidence `δ` that the program reads. -/
def TheoremLowerMainProg : Prop :=
  ∀ (P : List InstrO) (d : ℕ), 1 ≤ d → ∀ n : ℕ, 1 ≤ n → ∀ δ r0 R0 : ℚ, 0 < δ → δ < 1 → 0 < r0 → r0 ≤ R0 →
  ∀ (a : Fin d → ℚ) (K : Set (E d)), IsCompact K → Convex ℝ K →
    Metric.closedBall (toE a) (r0 : ℝ) ⊆ K → K ⊆ Metric.closedBall (toE a) (R0 : ℝ) →
  ∀ orc : (Fin d → ℚ) → ℕ → Bool, WeakMemOracle K orc →
  ∀ (B : ℝ) (D D' : ℕ → ℕ), MachineOK P K orc (initU d n δ r0 R0 a) n B D D' →
    (∀ δ' : ℝ, 0 < δ' → δ' < 1 / 2 → 4000000 ≤ d → d ^ 10 ≤ n → Real.log (1 / δ') ≤ n / (d : ℝ) ^ 6 →
      ∃ p : ENNReal, ENNReal.ofReal δ' < p ∧
        ProgProbNN P K orc (initU d n δ r0 R0 a) n r0 D D'
          (7 / 10 ^ 9 * ((d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt n / Real.log d +
            d * Real.sqrt (n * Real.log (1 / δ')) / (Real.log d * Real.sqrt (Real.log n)))) p) ∧
    (4000000 ≤ d → d ^ 10 ≤ n →
      ProgMean P K orc (initU d n δ r0 R0 a) n r0 D D'
        (371 / 10 ^ 11 * (d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt n / Real.log d)) ∧
    ProgMean P K orc (initU d n δ r0 R0 a) n r0 D D' (Real.sqrt n / (4 * Real.sqrt 3)) ∧
    ProgProb P K orc (initU d n δ r0 R0 a) n r0 D D' (Real.sqrt n / (8 * Real.sqrt 3)) (1 / 48)

open BitRAM BitRAMO Unified Minimax in
/-- **The minimax theorem, two-sided.** Constants `C, C', k` such that, for every input of `TheoremUnified`'s class
with every weak membership oracle, with the input size `S = sizeU δ r0 R0 a`: some learner within cost and space
`C' (d log(2dn/δ) S)^k` has every mean payoff at most `C (d^{3/2} √n log^5(2dn) + d √(n log(2/δ)) log^{9/2}(2dn)) + n δ`
and every quantile payoff at most `C (d^{3/2} √n log^5(2dn) + d √(n log(2/δ)) log^{9/2}(2dn))`;
`V⁺(G) ≤ V⁺_B(G) ≤ C (d^{3/2} √n log^5(2dn) + d √(n log(2/δ)) log^{9/2}(2dn)) + n δ` and
`V_δ(G) ≤ V_{δ,B}(G) ≤ C (d^{3/2} √n log^5(2dn) + d √(n log(2/δ)) log^{9/2}(2dn))` at `B = C' (d log(2dn/δ) S)^k`;
`√n / (4 √3) ≤ V⁺(G)`; and, if `d ≥ 4·10^6` and `n ≥ d^10`: `3.71·10^-9 d^{3/2} √n / log d ≤ V⁺(G)`;
`7.42·10^-9 d^{3/2} √n / log d ≤ V_δ(G)` for `δ < 1/2`;
`7·10^-9 (d^{3/2} √n / log d + d √(n log(1/δ)) / (log d √(log n))) ≤ V_δ(G)` for `δ < 1/2` with
`log(1/δ) ≤ n / d^6`; and `7.42·10^-9 (1 - δ)^{3/2} d^{3/2} √n / log d ≤ V_δ(G)` for `δ ≥ 1/2` with
`((1 - δ)/2) d ≥ 1024 (120 log d + 68)` and `((1 - δ)/2)^{3/2} d ≥ 10 (120 log d + 68)`. The minimax values are
bounded from both sides; no identity between the minimax and the maximin values is claimed. -/
def TheoremMinimaxTwoSided : Prop :=
  ∃ (C C' : ℝ) (k : ℕ),
    ∀ d : ℕ, 1 ≤ d → ∀ n : ℕ, 1 ≤ n → ∀ δ r0 R0 : ℚ, 0 < δ → δ < 1 → 0 < r0 → r0 ≤ R0 →
    ∀ (a : Fin d → ℚ) (K : Set (E d)), IsCompact K → Convex ℝ K →
      Metric.closedBall (toE a) (r0 : ℝ) ⊆ K → K ⊆ Metric.closedBall (toE a) (R0 : ℝ) →
    ∀ orc : (Fin d → ℚ) → ℕ → Bool, WeakMemOracle K orc →
      (∃ ℓ ∈ LearnersB K orc (initU d n δ r0 R0 a) n
          (C' * ((d : ℝ) * Real.log (2 * d * n / (δ : ℝ)) * sizeU δ r0 R0 a) ^ k),
        (∀ v ∈ payoffs K n (initU d n δ r0 R0 a) orc meanPosOf ℓ,
          v ≤ C * ((d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt n * Real.log (2 * d * n) ^ 5 +
              d * Real.sqrt (n * Real.log (2 / (δ : ℝ))) * Real.log (2 * d * n) ^ (9 / 2 : ℝ)) + n * (δ : ℝ)) ∧
        ∀ v ∈ payoffs K n (initU d n δ r0 R0 a) orc (quantileOf (δ : ℝ)) ℓ,
          v ≤ C * ((d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt n * Real.log (2 * d * n) ^ 5 +
              d * Real.sqrt (n * Real.log (2 / (δ : ℝ))) * Real.log (2 * d * n) ^ (9 / 2 : ℝ))) ∧
      valMean d n δ r0 R0 a K orc ≤
        valMeanB d n δ r0 R0 a K orc (C' * ((d : ℝ) * Real.log (2 * d * n / (δ : ℝ)) * sizeU δ r0 R0 a) ^ k) ∧
      valMeanB d n δ r0 R0 a K orc (C' * ((d : ℝ) * Real.log (2 * d * n / (δ : ℝ)) * sizeU δ r0 R0 a) ^ k) ≤
        C * ((d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt n * Real.log (2 * d * n) ^ 5 +
            d * Real.sqrt (n * Real.log (2 / (δ : ℝ))) * Real.log (2 * d * n) ^ (9 / 2 : ℝ)) + n * (δ : ℝ) ∧
      valQuant d n δ r0 R0 a K orc δ ≤
        valQuantB d n δ r0 R0 a K orc
          (C' * ((d : ℝ) * Real.log (2 * d * n / (δ : ℝ)) * sizeU δ r0 R0 a) ^ k) δ ∧
      valQuantB d n δ r0 R0 a K orc
          (C' * ((d : ℝ) * Real.log (2 * d * n / (δ : ℝ)) * sizeU δ r0 R0 a) ^ k) δ ≤
        C * ((d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt n * Real.log (2 * d * n) ^ 5 +
            d * Real.sqrt (n * Real.log (2 / (δ : ℝ))) * Real.log (2 * d * n) ^ (9 / 2 : ℝ)) ∧
      Real.sqrt n / (4 * Real.sqrt 3) ≤ valMean d n δ r0 R0 a K orc ∧
      (4000000 ≤ d → d ^ 10 ≤ n →
        371 / 10 ^ 11 * (d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt n / Real.log d ≤ valMean d n δ r0 R0 a K orc ∧
        ((δ : ℝ) < 1 / 2 →
          742 / 10 ^ 11 * (d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt n / Real.log d ≤ valQuant d n δ r0 R0 a K orc δ) ∧
        ((δ : ℝ) < 1 / 2 → Real.log (1 / (δ : ℝ)) ≤ n / (d : ℝ) ^ 6 →
          7 / 10 ^ 9 * ((d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt n / Real.log d +
              d * Real.sqrt (n * Real.log (1 / (δ : ℝ))) / (Real.log d * Real.sqrt (Real.log n))) ≤
            valQuant d n δ r0 R0 a K orc δ) ∧
        (1 / 2 ≤ (δ : ℝ) → 1024 * (120 * Real.log d + 68) ≤ (1 - (δ : ℝ)) / 2 * d →
          10 * (120 * Real.log d + 68) ≤ ((1 - (δ : ℝ)) / 2) ^ (3 / 2 : ℝ) * d →
          742 / 10 ^ 11 * (1 - (δ : ℝ)) ^ (3 / 2 : ℝ) * (d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt n / Real.log d ≤
            valQuant d n δ r0 R0 a K orc δ))

namespace Grow

/-- **The growing lower bound against losses fixed in advance** (`TheoremGrowFixed`). -/
theorem theoremGrowFixed : TheoremGrowFixed := by
  sorry

/-- **The growing lower bound against losses fixed in advance, for the programs of the oracle machine, in the objects
of `TheoremUnified`** (`TheoremGrowFixedProg`). -/
theorem theoremGrowFixedProg : TheoremGrowFixedProg := by
  sorry

end Grow

/-- **The lower bound on every learner** (`TheoremLowerMain`). -/
theorem theoremLowerMain : TheoremLowerMain := by
  sorry

/-- **The lower bound on every program of the oracle machine, in the objects of `TheoremUnified`**
(`TheoremLowerMainProg`). -/
theorem theoremLowerMainProg : TheoremLowerMainProg := by
  sorry

/-- **The minimax theorem, two-sided** (`TheoremMinimaxTwoSided`). -/
theorem theoremMinimaxTwoSided : TheoremMinimaxTwoSided := by
  sorry

namespace Matched.MatchedSanity

open BitRAM BitRAMO

/-- The hypotheses of `TheoremGrowG` and `TheoremGrowGProg` hold together at `d = 4·10^6`, `n = d^10`,
`δ = 2^{-d^4}`. -/
theorem growG_hyps_satisfiable :
    ∃ (d n : ℕ) (δ : ℝ), 1 ≤ d ∧ 1 ≤ n ∧ 0 < δ ∧ 4000000 ≤ d ∧ 60 ≤ Real.log (1 / δ) ∧
      (d : ℝ) ^ 6 * Real.log (1 / δ) ≤ n := by
  sorry

/-- The hypotheses of the matched clause of `TheoremMinimaxMatched` hold together at `d = 4·10^6`, `n = d^10` and the
rational `δ = 2^{-d^4}`, with `log (1/δ) ≥ 60`, and the closed unit ball about the rational centre `0`, compact,
convex, with a weak membership oracle. -/
theorem matched_hyps_satisfiable :
    ∃ (d n : ℕ) (δ : ℚ), 1 ≤ d ∧ 1 ≤ n ∧ 0 < δ ∧ δ < 1 ∧ 4000000 ≤ d ∧ d ^ 10 ≤ n ∧ (δ : ℝ) < 1 / 2 ∧
      Real.log (1 / (δ : ℝ)) ≤ n / (d : ℝ) ^ 6 ∧ 60 ≤ Real.log (1 / (δ : ℝ)) ∧
      IsCompact (Metric.closedBall (BitRAM.toE (0 : Fin d → ℚ)) 1) ∧
      Convex ℝ (Metric.closedBall (BitRAM.toE (0 : Fin d → ℚ)) 1) ∧
      ∃ orc : (Fin d → ℚ) → ℕ → Bool,
        BitRAMO.WeakMemOracle (Metric.closedBall (BitRAM.toE (0 : Fin d → ℚ)) 1) orc := by
  sorry

/-- At the point of `matched_hyps_satisfiable`, the lower bound of the matched clause of `TheoremMinimaxMatched` is
more than `10^8` times the bound `7.42·10^-9 d^{3/2} n^{1/2} / log d` of `TheoremMinimaxQ`. -/
theorem matched_exceeds_flat :
    10 ^ 8 * (742 / 10 ^ 11 * ((4000000 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt ((4000000 ^ 10 : ℕ) : ℝ) /
        Real.log ((4000000 : ℕ) : ℝ)) <
      7 / 10 ^ 9 * (((4000000 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt ((4000000 ^ 10 : ℕ) : ℝ) /
          Real.log ((4000000 : ℕ) : ℝ) +
        ((4000000 : ℕ) : ℝ) * Real.sqrt (((4000000 ^ 10 : ℕ) : ℝ) *
            Real.log (1 / (((1 / 2 : ℚ) ^ (4000000 ^ 4) : ℚ) : ℝ))) /
          (Real.log ((4000000 : ℕ) : ℝ) * Real.sqrt (Real.log ((4000000 ^ 10 : ℕ) : ℝ)))) := by
  sorry

open Unified UnifiedLower in
/-- Every hypothesis of `TheoremGrowGProg` and of the matched clause of `TheoremMinimaxMatched` holds at one point:
`d = 4·10^6`, `n = d^10`, the rational `δ = δ' = 2^{-d^4}`, the closed unit ball about the rational centre `0`
(`r0 = R0 = 1`) with a weak membership oracle, and the three-instruction program of `progU_hyps_satisfiable`, which
meets `MachineOK` with the windows `D = D' = 0` and some budget `B`. -/
theorem growGProg_matched_hyps_satisfiable :
    ∃ (d n : ℕ) (δ r0 R0 : ℚ) (a : Fin d → ℚ) (K : Set (E d)) (orc : (Fin d → ℚ) → ℕ → Bool) (P : List InstrO)
      (B : ℝ) (D D' : ℕ → ℕ),
      1 ≤ d ∧ 1 ≤ n ∧ 0 < δ ∧ δ < 1 ∧ 0 < r0 ∧ r0 ≤ R0 ∧ IsCompact K ∧ Convex ℝ K ∧
      Metric.closedBall (toE a) (r0 : ℝ) ⊆ K ∧ K ⊆ Metric.closedBall (toE a) (R0 : ℝ) ∧
      WeakMemOracle K orc ∧ MachineOK P K orc (initU d n δ r0 R0 a) n B D D' ∧
      (0 : ℝ) < δ ∧ 4000000 ≤ d ∧ 60 ≤ Real.log (1 / (δ : ℝ)) ∧ (d : ℝ) ^ 6 * Real.log (1 / (δ : ℝ)) ≤ n ∧
      d ^ 10 ≤ n ∧ (δ : ℝ) < 1 / 2 ∧ Real.log (1 / (δ : ℝ)) ≤ n / (d : ℝ) ^ 6 := by
  sorry

end Matched.MatchedSanity

namespace LowerDeltaQ.Sanity

open BitRAM BitRAMO

/-- The hypotheses of the last clause of `TheoremMinimaxQ` hold together at `d = 10^8`, `n = d^10` and the rational
`δ = 1/2`, with the closed unit ball about the rational centre `0`, compact, convex, with a weak membership oracle. -/
theorem minimaxQ_high_hyps_satisfiable :
    ∃ (d n : ℕ) (δ : ℚ), 1 ≤ d ∧ 1 ≤ n ∧ 0 < δ ∧ δ < 1 ∧ 4000000 ≤ d ∧ d ^ 10 ≤ n ∧ 1 / 2 ≤ (δ : ℝ) ∧
      1024 * (120 * Real.log d + 68) ≤ (1 - (δ : ℝ)) / 2 * d ∧
      10 * (120 * Real.log d + 68) ≤ ((1 - (δ : ℝ)) / 2) ^ (3 / 2 : ℝ) * d ∧
      IsCompact (Metric.closedBall (BitRAM.toE (0 : Fin d → ℚ)) 1) ∧
      Convex ℝ (Metric.closedBall (BitRAM.toE (0 : Fin d → ℚ)) 1) ∧
      ∃ orc : (Fin d → ℚ) → ℕ → Bool,
        BitRAMO.WeakMemOracle (Metric.closedBall (BitRAM.toE (0 : Fin d → ℚ)) 1) orc := by
  sorry

end LowerDeltaQ.Sanity

namespace UnifiedLower.LowerSanity

open BitRAM BitRAMO Unified
open RealRAM (Strategy Strats regretPts)
open Lower (Learner IsLearnerAd regretAd)

/-- The hypotheses of `TheoremLowerU` hold for every `d` and `n`: the closed unit ball about `0` (`r0 = R0 = 1`) and
the constant learner `0` on `Unit` with the Dirac measure. -/
theorem lowerU_hyps_satisfiable (d n : ℕ) :
    BodyU (Metric.closedBall (0 : E d) 1) 0 1 1 ∧ IsProbabilityMeasure (Measure.dirac ()) ∧
      IsLearnerAd (Metric.closedBall (0 : E d) 1) n (fun _ _ _ _ => 0 : Learner Unit d) := by
  sorry

/-- The hypotheses of `TheoremLowerUProg` hold for every `d`, `n` and `δ`: the closed unit ball about the rational
centre `0` (`r0 = R0 = 1`) is compact and convex, has an exact membership oracle, which is a weak membership oracle;
and for every oracle the program `M (-1) := -2`, `play (-1)`, `jmp 1`, which plays the point `0` in every round and
reads no coin, meets `MachineOK` on the input with some cost bound `B` and the windows `D = D' = 0`. -/
theorem progU_hyps_satisfiable (d n : ℕ) (δ : ℚ) :
    IsCompact (Metric.closedBall (toE (0 : Fin d → ℚ)) 1) ∧
      Convex ℝ (Metric.closedBall (toE (0 : Fin d → ℚ)) 1) ∧
      Metric.closedBall (toE (0 : Fin d → ℚ)) ((1 : ℚ) : ℝ) ⊆ Metric.closedBall (toE (0 : Fin d → ℚ)) 1 ∧
      Metric.closedBall (toE (0 : Fin d → ℚ)) 1 ⊆ Metric.closedBall (toE (0 : Fin d → ℚ)) ((1 : ℚ) : ℝ) ∧
      (∃ orc : (Fin d → ℚ) → ℕ → Bool, WeakMemOracle (Metric.closedBall (toE (0 : Fin d → ℚ)) 1) orc ∧
        ∀ y k, orc y k = true ↔ toE y ∈ Metric.closedBall (toE (0 : Fin d → ℚ)) 1) ∧
      ∀ orc : (Fin d → ℚ) → ℕ → Bool, ∃ B : ℝ,
        MachineOK [.base (.const (-1) (-2)), .base (.play (-1)), .base (.jmp 1)]
          (Metric.closedBall (toE (0 : Fin d → ℚ)) 1) orc (initU d n δ 1 1 0) n B (fun _ => 0) (fun _ => 0) := by
  sorry

end UnifiedLower.LowerSanity

namespace V25.V25Sanity

open BitRAM BitRAMO Unified UnifiedLower UnifiedLower.LowerSanity Fixed Minimax Matched Matched.MatchedSanity
open RealRAM (Strategy)
open Lower (Learner IsLearnerAd regretAd)

/-- A strategy with losses fixed in advance is a strategy of `StratsLowU`. -/
theorem stratsFixed_subset {d : ℕ} (K : Set (E d)) (n : ℕ) (r0 : ℝ) : StratsFixed K n r0 ⊆ StratsLowU K n r0 := by
  sorry

/-- The constant loss `1/2` has losses fixed in advance: it lies in `StratsFixed K n r0` on every convex `K`, at
every inner radius `r0 > 0`. -/
theorem halfStrat_mem_fixed {d : ℕ} {K : Set (E d)} (hK : Convex ℝ K) (n : ℕ) {r0 : ℝ} (hr0 : 0 < r0) :
    halfStrat d ∈ StratsFixed K n r0 := by
  sorry

/-- On every body of `BodyU`, for every `n`, there is a strategy with losses fixed in advance. -/
theorem stratsFixed_nonempty {d : ℕ} {K : Set (E d)} {a : E d} {r0 R0 : ℝ} (hb : BodyU K a r0 R0) (n : ℕ) :
    (StratsFixed K n r0).Nonempty := by
  sorry

/-- `LowerProbFixed` holds at the threshold `0` with probability `1` for every learner on a convex nonempty `K` and
every `r0 > 0`: against the constant loss `1/2` the regret is `0`. -/
theorem lowerFixed_zero {d : ℕ} {K : Set (E d)} (hK : Convex ℝ K) (hne : K.Nonempty) (n : ℕ) {r0 : ℝ}
    (hr0 : 0 < r0) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (pol : Learner Ω d) :
    LowerProbFixed K n r0 μ pol 0 1 := by
  sorry

/-- `ProgProbFixed` holds at the threshold `0` with probability `1` for every program, on a convex nonempty `K`, every
`r0 > 0` and all windows: the constant loss `1/2` in closed loop with the program, with the noise `0`, is an
environment of `TheoremUnified` on the coin space, and the regret against it is `0`. -/
theorem progFixed_zero {d : ℕ} (P : List InstrO) {K : Set (E d)} (hK : Convex ℝ K) (hne : K.Nonempty)
    (orc : (Fin d → ℚ) → ℕ → Bool) (s0 : State d) (n : ℕ) {r0 : ℝ} (hr0 : 0 < r0) (D D' : ℕ → ℕ) :
    ProgProbFixed P K orc s0 n r0 D D' 0 1 := by
  sorry

/-- The hypotheses of clause (a) of `TheoremLowerMain` hold together at `d = 4·10^6`, `n = d^10`, `δ = 2^{-d^4}`,
with `log (1/δ) = d^4 log 2 ≥ 60`, so that the `δ` term is read there. -/
theorem lowerMain_a_hyps_satisfiable :
    ∃ (d n : ℕ) (δ : ℝ), 1 ≤ d ∧ 1 ≤ n ∧ 0 < δ ∧ δ < 1 / 2 ∧ 4000000 ≤ d ∧ d ^ 10 ≤ n ∧
      Real.log (1 / δ) ≤ n / (d : ℝ) ^ 6 ∧ 60 ≤ Real.log (1 / δ) := by
  sorry

/-- Every hypothesis of `TheoremLowerMain` and of its clause (a) holds at one point: `d = 4·10^6`, `n = d^10`,
`δ = 2^{-d^4}` (with `log (1/δ) ≥ 60`), the closed unit ball about `0` (`r0 = R0 = 1`), a body of `BodyU`, and the
constant learner `0` on `Unit` with the Dirac measure. -/
theorem lowerMain_hyps_satisfiable :
    ∃ (d n : ℕ) (a : E d) (r0 R0 : ℝ) (K : Set (E d)) (δ : ℝ),
      1 ≤ d ∧ 1 ≤ n ∧ BodyU K a r0 R0 ∧ IsProbabilityMeasure (Measure.dirac ()) ∧
      IsLearnerAd K n (fun _ _ _ _ => 0 : Learner Unit d) ∧
      0 < δ ∧ δ < 1 / 2 ∧ 4000000 ≤ d ∧ d ^ 10 ≤ n ∧ Real.log (1 / δ) ≤ n / (d : ℝ) ^ 6 ∧
      60 ≤ Real.log (1 / δ) := by
  sorry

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
  sorry

/-- `TheoremGrowFixed` implies `TheoremGrowG`: a strategy with losses fixed in advance is one of `StratsLowU`. -/
theorem growG_of_growFixed (h : TheoremGrowFixed) : TheoremGrowG := by
  sorry

/-- `TheoremGrowFixedProg` implies `TheoremGrowGProg`. -/
theorem growGProg_of_growFixedProg (h : TheoremGrowFixedProg) : TheoremGrowGProg := by
  sorry

/-- `TheoremMinimaxTwoSided` implies `TheoremMinimaxMatched`: drop the clause for `δ < 1/2` of `TheoremMinimaxQ`. -/
theorem minimaxMatched_of_twoSided (h : TheoremMinimaxTwoSided) : TheoremMinimaxMatched := by
  sorry

/-- `TheoremMinimaxTwoSided` implies `TheoremMinimaxQ`, at the constant `2 max(C, 0)`: the upper threshold
`C (d^{3/2} √n log^5(2dn) + d √(n log(2/δ)) log^{9/2}(2dn))` is at most `2 max(C, 0) d^{3/2} √n log^5(2dn/δ)`
(`UW.thrUW_le`); the cost bound and the lower clauses are the same, the matched clause is dropped. -/
theorem minimaxQ_of_twoSided (h : TheoremMinimaxTwoSided) : TheoremMinimaxQ := by
  sorry

end V25.V25Sanity

namespace Minimax.MinimaxSanity

open BitRAM BitRAMO

/-- The payoffs of every learner of `Learners` on a convex nonempty `K` form nonempty sets inside `[0, n]` for the mean
and inside `[-n, n]` for the quantile at every level `δ' < 1`. -/
theorem payoffs_bounded {d : ℕ} (K : Set (E d)) (orc : (Fin d → ℚ) → ℕ → Bool) (s0 : State d) (n : ℕ)
    (ℓ : ProgWin) (hK : Convex ℝ K) (hne : K.Nonempty) (hℓ : ℓ ∈ Learners K orc s0 n) :
    (payoffs K n s0 orc meanPosOf ℓ).Nonempty ∧ payoffs K n s0 orc meanPosOf ℓ ⊆ Set.Icc 0 (n : ℝ) ∧
      ∀ δ' : ℝ, δ' < 1 → (payoffs K n s0 orc (quantileOf δ') ℓ).Nonempty ∧
        payoffs K n s0 orc (quantileOf δ') ℓ ⊆ Set.Icc (-(n : ℝ)) n := by
  sorry

/-- The mean of the positive part read from the tail of an almost everywhere strongly measurable `X` is
`∫ max(X, 0) dμ`. -/
theorem meanPosOf_tail_eq_integral {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ)
    (hX : AEStronglyMeasurable X μ) : meanPosOf (fun u => μ {ω | u < X ω}) = ∫ ω, max (X ω) 0 ∂μ := by
  sorry

end Minimax.MinimaxSanity

end AdversarialBco
