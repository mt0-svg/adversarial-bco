/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Bit.BLRoundBasic

@[expose] public section

/-!
# Piece C: the facts of the setting

What `BudOK` and DET at the horizon `s + 1` with `τ(s + 1) = s` give at round `s` (E1):
the draws (`e_ξ ≤ 2^{-p}`, `e_ζ ≤ 2^{-p-1}`), `|ξ_s| ≤ Ξ`, `|A°_u| ≤ δe^{-1/2} ≤ Λ^{1/2}` for `u ≤ τ`, `λ'` against `λ`.
-/

namespace AdversarialBco.Bit.BLP.RC

open AdversarialBco.Poly
open AdversarialBco.Poly.Layer2 (inv_norm_le psd_trans)
open AdversarialBco.Poly.LeanAp (oNorm_eq oNorm_add_le oNorm_sub_le oNorm_smul abs_dot_le oNorm_sq oNorm_nonneg)
open Matrix

variable {d : ℕ}

/-! ## The setting of round `s` -/

theorem tau_le {c : Df2Ctx d} {π : Df2Path d} {s : ℕ} (h : c.tau π (s + 1) = s) : s ≤ c.tau π (s + 1) := by
  rw [h]

end AdversarialBco.Bit.BLP.RC
