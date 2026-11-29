/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Unified.EngDefs
public import AdversarialBco.Bit.BLRoundCtx
public import AdversarialBco.Bit.BLRoundAlg
public import AdversarialBco.Bit.BLRoundPlay

@[expose] public section

/-!
# Piece C for BL-O, the play: `PlayCO`

Bit/BLRoundPlay.lean at `k` (Lemma TRACK-2 and the error E6 of one round): with `μ' = μ°` and `A' = (I + H) A°`,
`X' - X° = (1 - λ)(H A°ξ' + A°(ξ' - ξ)) + (λ - λ')(I + H) A°ξ'`, so `|X' - X°| ≤ X̄`. BL-O's point
`X' = μ' + (1 - λ') A'ξ'` (`XO`) is BL's; it reads neither the gauge nor the oracle.
-/

namespace AdversarialBco.Unified.EngC

open AdversarialBco AdversarialBco.Poly
open AdversarialBco.Poly.LeanAp (oNorm_eq oNorm_add_le oNorm_sub_le oNorm_smul abs_dot_le oNorm_sq oNorm_nonneg)
open AdversarialBco.Unified.BLO AdversarialBco.Unified.Eng
open AdversarialBco.Unified.BudK (poK parK)
open AdversarialBco.Bit.BLP (Par St cV cM opN)
open AdversarialBco.Bit.BLP.RC
open Matrix

variable {d : ℕ}

theorem cV_XO (c : CfgO d) (st : St d) (ξ : Fin d → ℚ) :
    cV (XO c st ξ) = cV st.mu + ((1 - c.par.lam : ℚ) : ℝ) • (cM st.A *ᵥ cV ξ) := by
  unfold XO; rw [cV_add, cV_smul, cM_mulVec]

end AdversarialBco.Unified.EngC
