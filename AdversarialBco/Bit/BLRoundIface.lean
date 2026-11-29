/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Bit.BLRun

@[expose] public section

/-!
# Piece C of the run proposition of BL: the cut C1 / C2

`RoundC` of Bit/BLRun.lean is cut in two:

* C1 (`C1Stmt`): BL's round arithmetic R5 to R10 against P°'s update of round `s` (Lemmas TRACK, TRACK-2 and DOM
  with E1 to E11): BL's two guards before the test do not act, and
  its new pair and fields are tracked against P°'s `An`, `Pn An`, `bn`, `kn`, `Gn`, `ln` with the bounds of `Track` at
  `s + 1`; with the observation, `q` and `w` errors that line μ reads.
* C2 (`C2Stmt`): the test call, the fire decision and line μ (Lemmas SEL, VAL and GUARD
  with E12 to E16 and E18): from C1's conclusions, the checked advice `advQ` is accepted by P°'s routine at both calls,
  so either both learners fire or both continue, and `Track` holds at `s + 1`.

`roundC_of : C1Stmt → C2Stmt → RoundC`. The hypotheses of `RoundC` other than `O3SpecQ` and the advice are bundled in
`RCHyp`; BL's values of R5 to R9 in `rv`, verbatim from `step`.
-/

namespace AdversarialBco.Bit.BLP

open MeasureTheory
open AdversarialBco.BitRAM
open AdversarialBco.RealRAM (Strategy lossAd polytope)
open AdversarialBco.Poly
open AdversarialBco.Poly.Layer2 (kTh WΩ)
open AdversarialBco.Bit.Cpl
open AdversarialBco.Bit.Asm
open Matrix

variable {d : ℕ}

namespace RC

/-- BL's values of R5 YOBS to R9 INCR in mode `run`. -/
structure RV (d : ℕ) where
  Y : ℚ
  c : ℚ
  a : ℚ
  q : ℚ
  s1 : ℚ
  s3 : ℚ
  rq : ℚ
  s2 : ℚ
  s4 : ℚ
  A : Matrix (Fin d) (Fin d) ℚ
  B : Matrix (Fin d) (Fin d) ℚ
  b : Fin d → ℚ
  k : ℚ
  g : Fin d → ℚ
  G : Fin d → ℚ
  l : ℚ

end RC

end AdversarialBco.Bit.BLP
