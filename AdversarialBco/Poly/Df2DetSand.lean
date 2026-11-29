/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Poly.Df2DetRegion

@[expose] public section

/-!
# DET, the sandwich and the deviations

The paper's subsection on the test (part 1 of Q at `κ`) on the run, for a round `t ≤ τ` and a point `y` of the past
ellipsoids `S_t` (and of `B_R` for the deviations); the sums run over the rounds `u ≤ t`, index `t + 1`:

* (i) `sReg ≤ T + ν` (prop:ons:q-lower, X5), `ν = n δ_e/λ²`;
* (ii) `T ≤ sReg + (3/4) W + ν` (Taylor and prop:s-sc, X4);
* (iv) `|T̂ - T| ≤ dev` (events LQ and DQ);
* part 1 of Q: `η T ≤ η ĥqReg^κ + η dev_κ - Ω` (events LQ and DQ, with `Ω = (η κ/2) W`, `κ = 1/4`).
-/

open Matrix MeasureTheory
open scoped Matrix

namespace AdversarialBco.Poly

open Layer2

namespace DetBase

variable {d : ℕ} {c : Df2Ctx d} {δ : ℝ} {π : Df2Path d} {m : ℕ}

theorem si_at (H : DetBase c δ π m) {u : ℕ} (hu : u ≤ c.tau π m) : c.SIat π u :=
  H.si (H.le_tau_lt hu) (H.stOK_of_stInv (H.stInv_le_tau u hu))

theorem AAinv (H : DetBase c δ π m) {u : ℕ} (hu : u ≤ c.tau π m) :
    ((c.st π u).A * (c.st π u).Aᵀ)⁻¹ = (c.st π u).P := by
  have hI := H.stInv_le_tau u hu; rw [hI.AA]; exact Matrix.inv_eq_right_inv hI.SP

end DetBase

end AdversarialBco.Poly
