/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Poly.Df2DetGuard

@[expose] public section

/-!
# DET, the accuracy of the three calls

The induction on the run, rounds `s ≤ τ`: the test call is accurate (its ball lies in
`R⁻_s`: `B(0, 1 - ε) ⊆ K_ε` at the first round, the ball of the inner-ball lemma of the round before after it); the
inner-ball lemma at a
round where the statistic is above `-θ ρ` (`Φ'(pt) ≤ (c₁ - γ) ρ - 2` from the online Newton inequality with defects,
the gradient bound and IB-geo) puts the ball of line μ in `R⁻_{s+1} ⊆ R⁺_s`, so line μ is accurate; and a round `τ`
that does not fire continues the epoch.
-/

open Matrix
open scoped Matrix

namespace AdversarialBco.Poly

open Layer2

namespace Df2Ctx

variable {d : ℕ} (c : Df2Ctx d) (π : Df2Path d)

/-- A round from a running mode continues the epoch when it passes the four guards, the test call returns a point
where the statistic is above `-θ ρ` and line μ returns a point. -/
theorem cont_of (s : ℕ) (h : c.mode π s = .run (c.st π s)) (h1 : ¬ c.GdA π s) (h2 : ¬ c.GdT π s)
    (h3 : ¬ c.GdZ π s) {pt : Fin d → ℝ} (htc : c.tcall π s = some pt)
    (h4 : ¬ c.Xi π s pt ≤ -(c.p.theta * c.p.rho)) (h5 : ¬ c.GdW π s) {mu' : Fin d → ℝ}
    (hmc : c.mcall π s ((1 - c.p.sb) • pt) (c.p.sb * (1 - c.p.eps)) = some mu') : c.cont π s := by
  refine ⟨c.stNext π s pt mu', ?_, rfl⟩
  unfold GdA GdT GdZ GdW at *
  rw [c.mode_succ_of_run π s h, nextAP_unfold, ite_of_neg h1, ite_of_neg h2, ite_of_neg h3, htc]
  simp only
  rw [ite_of_neg h4, ite_of_neg h5, hmc]

end Df2Ctx

end AdversarialBco.Poly
