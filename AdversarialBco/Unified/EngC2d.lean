/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Unified.EngC2c

@[expose] public section

/-!
# Piece C for BL-O, part C2 (d): line μ, `C2O` and the round

Bit/BLRoundC2.lean (E16, E18, Lemma VAL, C2) for BL-O at `k`: BL-O's Newton point of line μ against P°'s, BL-O's guard
`W` does not act, P°'s line μ under the advice returns BL-O's point `μ'` (its call through `apSpecO` on `regO`), and
`c2O : C2O`, `roundCO : RoundCO`.
-/

namespace AdversarialBco.Unified.EngC

open AdversarialBco AdversarialBco.Poly
open AdversarialBco.Unified.BLO AdversarialBco.Unified.Eng AdversarialBco.Unified.Asm
open AdversarialBco.Bit.BLP (Par St Mode init rnd sqrtDn rndM rndV frob2 cV cM opN LT Lmu rB eBL CallQ)
open AdversarialBco.Bit.BLP.RC
open Matrix

variable {d : ℕ}

/-- The objective of BL's line μ, `ellF(P'_+, w'_μ, ·)` up to a constant. -/
theorem obj_M (c : CfgO d) (n : ℕ) (st : St d) (ξ : Fin d → ℚ) (r : RV d) (y : Fin d → ℝ) :
    (callMO c n st ξ r).obj y = ellF (cM r.B * (cM r.B)ᵀ) (cV (wmuO c st ξ r)) y -
      cV (wmuO c st ξ r) ⬝ᵥ ((cM r.B * (cM r.B)ᵀ) *ᵥ cV (wmuO c st ξ r)) / 2 := by
  have hs : (cM r.B * (cM r.B)ᵀ)ᵀ = cM r.B * (cM r.B)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [← obj_ellF _ hs]
  unfold CallQ.obj
  change y ⬝ᵥ (cM (r.B * r.Bᵀ) *ᵥ y) / 2 - cV ((r.B * r.Bᵀ) *ᵥ wmuO c st ξ r) ⬝ᵥ y = _
  rw [cM_mulVec, cM_mul, cM_transpose]


end AdversarialBco.Unified.EngC

