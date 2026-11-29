/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Poly.MachAPLine
public import AdversarialBco.Poly.Df2Oracle

@[expose] public section

/-!
# The subroutine AP in VL: Procedure SEP

SEP asks the values `gev Q V σ x η`, the gauge value of `Q` around `a₀` with the cap `B` (the natural variable
`nB + 11`). Its state during the searches is `SRel`: the flag `sB + 61` (`0` after a failure), the point `y` in the
array `aB + 2`, the length `ℓ` in `sB + 60`, the scales `δ` in the array `aB + 3`; its result is `SepRes`, the flag,
the point and the vector `g` in the array `aB + 6`. The rules: `runs_sepCoordTurn` (one search), the loops of the
tail (`runs_sepMinLoop`, `runs_sepPlusLoop`, `runs_sepMinusLoop`, `runs_sepGLoop`), `runs_sepTail` and
`runs_sepCode`, which computes `sep` through `sep_eq_bind`.
-/

namespace AdversarialBco.Poly.AP

open AdversarialBco AdversarialBco.RealRAM AdversarialBco.Poly.Mach AdversarialBco.Poly.Mach.VL Matrix

variable {d : ℕ} {L : Layout} {w : World d} {memQ : Cmd}


/-- `nmem_tac` through the lists of SEP. -/
macro "nmemS" : tactic => `(tactic| ((try simp only [lineN, lineS, lineA, sepS, sepA]); nmem_tac))

end AdversarialBco.Poly.AP
