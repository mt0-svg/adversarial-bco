/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Poly.Df2EvSIRound
public import AdversarialBco.Poly.CoverProof
public import AdversarialBco.Poly.Df2EvSIArith
public import AdversarialBco.Poly.Df2SIFactsProof

@[expose] public section

/-!
# The event LQ: levels and arithmetic

Lemma LQ on setting (E) bounds `μ(G ∩ ¬LQ)` by `δ_e/21`: for a point `c` of a net of `B_R` at scale `δ⁴`, the
increments `Y_s ⟨P_s A_s ξ_s, c - μ_s⟩/(1 - λ) - ⟨s'_s(μ_s), c - μ_s⟩ = ⟨ĝ_s - s'_s(μ_s), c - μ_s⟩` go to
`lemmaU_setE` with the direction `phiL c`; up to `τ` their second moments sum to at most `VL`, they are at most `RL`,
and the sums at `y` and at `c` differ by at most `n Gq δ⁴`. This file holds the levels (`xq`, `qL`, `VL`, `RL`, `Gq`),
the parameters in these terms, the arithmetic of the lemma (`lq_arith`) and the growth of the direction
(`phiL_growth`).
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Matrix

namespace AdversarialBco.Poly.EvSI

open Layer2

variable {d : ℕ}

/-! ## On the path -/

section path

variable {n : ℕ} {δ : ℝ} {Kt : Set (E d)} {ap : ApFun d} {π : Df2Path d} {m : ℕ}

theorem sqrt_dot_le_of {a : Fin d → ℝ} {R : ℝ} (hR : 0 ≤ R) (h : a ⬝ᵥ a ≤ R ^ 2) : Real.sqrt (a ⬝ᵥ a) ≤ R := by
  rw [← Real.sqrt_sq hR]; exact Real.sqrt_le_sqrt h

end path

end AdversarialBco.Poly.EvSI
