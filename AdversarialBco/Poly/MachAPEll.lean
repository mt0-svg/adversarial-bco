/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Poly.MachAPSep

@[expose] public section

/-!
# The subroutine AP in VL: the central cut and Procedure ELL-cap

The state of ELL-cap: `A` and `a` in the arrays `aB + 9`, `aB + 10`; the recorded point in the array `aB + 11`, its
flag in the scalar `sB + 104` and its value of `F` in `sB + 105`; the flags `sB + 102` (`1` while running) and
`sB + 103` (`0` after a failure); a returned point stays in `aB + 10`. The rules: `runs_cutCode` (the central cut,
`ccUpdate` through `ccUpdate_eq`), the steps, the constants, the start, the end and `runs_ellCapCode`.
-/

namespace AdversarialBco.Poly.AP

open AdversarialBco AdversarialBco.RealRAM AdversarialBco.Poly.Mach AdversarialBco.Poly.Mach.VL Matrix

variable {d : ℕ} {L : Layout} {w : World d} {memQ : Cmd}



/-- Membership in the lists of ELL-cap. -/
macro "inE" : tactic => `(tactic| (simp only [s3S, s3A, cutN, cutS, cutA, List.mem_append, List.mem_cons,
  List.mem_range'_1, List.not_mem_nil, or_false, not_or, not_and, not_lt]; (repeat' apply And.intro); all_goals lay))
/-- Inclusion of lists of ELL-cap. -/
macro "subE" : tactic => `(tactic| (intro j hj; simp only [s3S, s3A, cutN, cutS, cutA, List.mem_append,
  List.mem_cons, List.mem_range'_1, List.not_mem_nil, or_false] at hj ⊢; omega))


/-- Inclusion in the lists of a step. -/
macro "subST" : tactic => `(tactic| (intro j hj; simp only [stepS, stepA, sepS, sepA, s3S, s3A, cutN, cutS, cutA,
  List.mem_append, List.mem_cons, List.mem_range'_1, List.not_mem_nil, or_false] at hj ⊢; omega))

/-- A scalar of a step. -/
macro "stepIn" : tactic =>
  `(tactic| (simp only [stepS, List.mem_append, List.mem_cons, List.mem_range'_1, List.not_mem_nil, or_false, or_true,
    true_or] <;> omega))

/-- A variable outside the lists of a step. -/
macro "nmemST" : tactic => `(tactic| (simp only [stepS, stepA]; nmem_tac))

end AdversarialBco.Poly.AP
