/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Unified.EllOBrPre

@[expose] public section

/-!
# UNI-ELL (c): the BIS-O branch on the oracle machine

`d = 1`, after the constants up to `λ` of ELL-R's inner block (`XV.ellJ`): BIS-R's constants (`xbisSet`), the
constants of step 2 at the scale `2^{λ+1}` (`xconstO`), the loop of BIS-O (`xbisLoopT` with the test command
`xtestOB`) and ELL-R's output (`xellOut`) into the inner block.
-/

namespace AdversarialBco.Uni.EllO

open AdversarialBco AdversarialBco.Poly.Mach AdversarialBco.Bit.Transfer AdversarialBco.Bit.RQ Matrix

variable {d : ℕ}

set_option Elab.async false

/-- The BIS-O branch: BIS-R's constants, the constants of step 2, the loop, ELL-R's output. -/
def xbisBrO (L : Layout) (B : EllOBlk) (sepc gc : XCmdO → XCmdO) (TB : XCmdO) : XCmdO :=
  .seq (.base (xbisSet L B.inner (B.o + 83) (B.o + 95) (B.o + 155) (B.rE + 65)))
  (.seq (.base (xconstO L B (B.rE + 73) (B.rE + 74) (B.rE + 58) (B.rE + 72) (B.rE + 69)))
  (.seq (xbisLoopT L B.inner (xtestOB L B sepc gc TB) (B.o + 83) (B.o + 95) (B.aW + 2) (B.rE + 65))
    (.base (xellOut L B.inner (B.o + 83) (B.o + 95) (B.aW + 2) (B.rE + 65)))))

/-- The units of the BIS-O branch with a test block of `Kt` units. -/
def bisBrOU (I : EllOI d) (κ Kt : ℕ) : ℕ :=
  (24 * I.base.lam + 57) + (constOU (cstX I (I.base.lam + 1) κ) +
    (((I.base.lam + 1) * (bkbT d (stepU I Kt) + 2) + 4) + (8 * d + 8)))

end AdversarialBco.Uni.EllO
