/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Poly.MachAPBase

@[expose] public section

/-!
# The subroutine AP in VL: Procedure LINE

LINE asks the values `lev Q V σ i s η`, the gauge value at `y + s e_i` (`y` the array `aB + 2`, `i` the natural
variable `nB + 6`) with error `η`. Its state is `LRel`: the flags `sB + 28` (`0` after a failure) and `sB + 29` (`1`
while running), the window in `sB + 21 .. 27` (`WinAt`) and the result in `sB + 30, 31`; `LRes` is the result
alone. The rules: `runs_lineEv` (one value, then the rest of the code or the failure), `runs_lineFirstCode`,
`runs_lineHalveCode`, `runs_lineCheck`, and `runs_lineCode`, which computes `line` through `line_eq_lineEnd`.
-/

namespace AdversarialBco.Poly.AP

open AdversarialBco AdversarialBco.RealRAM AdversarialBco.Poly.Mach AdversarialBco.Poly.Mach.VL Matrix

variable {d : ℕ} {L : Layout} {w : World d} {memQ : Cmd}

/-- Membership of offsets in the lists of a piece, keeping the hypotheses on the offsets. -/
macro "mem_tac'" : tactic =>
  `(tactic| (intro i hi; simp only [apN, apS, apA, List.mem_cons, List.mem_append, List.mem_range'_1,
    List.not_mem_nil, or_false] at hi ⊢; all_goals omega))


/-! ## Known values of scalars -/

set_option hygiene false in
/-- One side condition on a known value. -/
macro "kn_one" : tactic => `(tactic| first
  | exact hp.sB_sQ (by lay) (by lay)
  | nmem_tac
  | simp)

/-- The side conditions on a list of known values. -/
macro "kn_tac" : tactic =>
  `(tactic| (simp only [List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]; (repeat' apply And.intro); all_goals (try dsimp only); all_goals kn_one))

/-! ## The check of a window and the loop -/

/-- `nmem_tac` through the lists of LINE. -/
macro "nmem'" : tactic => `(tactic| ((try simp only [lineN, lineS, lineA]); nmem_tac))

end AdversarialBco.Poly.AP
