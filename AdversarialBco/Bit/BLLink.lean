/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Bit.BLPure
public import AdversarialBco.Bit.Assembly

@[expose] public section

/-!
# The objective of BL's call

`CallQ.obj`: the objective `yᵀPy/2 - f·y` of a call of BL's class (`CallQ`, Bit/BLPure.lean).
-/

namespace AdversarialBco.Bit.BLP

open AdversarialBco.BitRAM
open AdversarialBco.RealRAM (Strategy polytope)
open AdversarialBco.Poly (oNorm oBall)
open AdversarialBco.Bit.Asm
open Matrix

variable {d : ℕ}

/-- The objective of a call, `yᵀPy/2 - f·y`. -/
noncomputable def CallQ.obj (D : CallQ d) (y : Fin d → ℝ) : ℝ :=
  y ⬝ᵥ (D.P.map ((↑) : ℚ → ℝ) *ᵥ y) / 2 - (fun j => (D.f j : ℝ)) ⬝ᵥ y

end AdversarialBco.Bit.BLP
