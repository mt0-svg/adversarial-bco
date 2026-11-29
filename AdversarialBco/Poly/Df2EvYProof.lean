/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Poly.Df2EvVSum
public import AdversarialBco.Poly.Df2EvMeas
public import AdversarialBco.Poly.Df2Layer2Proof

@[expose] public section

/-!
# The budget of Y: the frozen functions and one round

With `B = 4 L²/ε²` (`yB`) and, for the rounds `u < m`, `Z_u = 1{π(X_u) ≤ √L} min(Y_u², B)`:

* the frozen functions of the parameter, the state and the draw that the process reads (`pOf`, `jOf`, `aOf`, `fOf`,
  `zOf`), and their measurability from (L1) (`Df2EpochMeas`);
* one round: `4 P² + 8 v²/ε² ≤ 8 + 10 v²/ε²` for `P = pip(X_u)`, `v = P - 1`, `ε ≤ 1/2` (`round_arith`), the bounds on
  the event Pi (`jOf_bounds`), and the integral of the bound of a round against the law of the draw
  (`integral_fOf_le`).
-/

open MeasureTheory ProbabilityTheory
open Matrix
open scoped Matrix ENNReal

namespace AdversarialBco.Poly

open Layer2 ApMeas

namespace EvGY

section Frozen

variable {d : ℕ} (n : ℕ) (δ : ℝ) {Θ : Type} [MeasurableSpace Θ] (Kθ : Θ → Set (E d)) (gθ : ℕ → Θ → E d → ℝ)

/-- The play lies in the body. -/
theorem play_mem (K : Set (E d)) (hK : Convex ℝ K) (hKc : IsClosed K) (hball : Metric.closedBall 0 1 ⊆ K)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (x : E d) : (pipOf K ε x)⁻¹ • x ∈ K := by
  have h := pip_play_mem K hK hKc hball ε hε0 hε1 x
  have h0 : (0 : E d) ∈ K := hball (Metric.mem_closedBall_self zero_le_one)
  have h1 := hK.smul_mem_of_zero_mem h0 h (t := 1 - ε) ⟨by linarith, by linarith⟩
  rwa [smul_smul, mul_inv_cancel₀ (by linarith : (1 - ε) ≠ 0), one_smul] at h1

variable {m : ℕ} (ap : ApFun d)


end Frozen

/-! ## One round of Y -/

/-- `4 P² + 8 v²/ε² ≤ 8 + 10 v²/ε²` for `v = P - 1`, `ε ≤ 1/2`. -/
theorem round_arith (P ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    4 * P ^ 2 + 8 * (P - 1) ^ 2 / ε ^ 2 ≤ 8 + 10 / ε ^ 2 * (P - 1) ^ 2 := by
  have h1 : 4 * P ^ 2 ≤ 8 + 8 * (P - 1) ^ 2 := by nlinarith [sq_nonneg (P - 2)]
  have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
  have h2 : 8 * (P - 1) ^ 2 ≤ 2 * (P - 1) ^ 2 / ε ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hε2 (sq_nonneg (P - 1))]
  have h3 : 10 / ε ^ 2 * (P - 1) ^ 2 = 2 * (P - 1) ^ 2 / ε ^ 2 + 8 * (P - 1) ^ 2 / ε ^ 2 := by ring
  linarith

/-- The sigma-field of round `u` given the draw: `𝒢_u ∨ σ(ξ_u)`. -/
abbrev hOf {d : ℕ} {Ω : Type} {m0 : MeasurableSpace Ω} (𝒢 : Filtration ℕ m0) (ξ : ℕ → Ω → Fin d → ℝ) (u : ℕ) :
    MeasurableSpace Ω :=
  𝒢 u ⊔ MeasurableSpace.comap (ξ u) inferInstance

end EvGY

end AdversarialBco.Poly
