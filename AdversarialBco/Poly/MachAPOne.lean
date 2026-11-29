/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Poly.MachAPCap
public import AdversarialBco.Poly.Df2Oracle

@[expose] public section

/-!
# The subroutine AP in VL: procedure ELL-1

For `d = 1`, `runs_ellOneCode`: the code of ELL-1 answers `ellOne` on the entries `0` of its arrays within
`kOne Kq (oneCnt R p w e)` steps; `oneCnt` bounds the bisection count without reading `a₀`. `runs_ellOneTurn` is one
halving of the bisection.
-/

namespace AdversarialBco.Poly.AP

open AdversarialBco AdversarialBco.RealRAM AdversarialBco.Poly.Mach AdversarialBco.Poly.Mach.VL Matrix

variable {d : ℕ} {L : Layout} {w : World d} {memQ : Cmd}



/-- Inclusion in the lists of AP for ELL-1. -/
macro "subO" : tactic => `(tactic| (intro j hj; simp only [apN, apS, apA, oneC1, oneC2, oneC3, turnS, List.map_cons,
  List.map_nil, SI.dst, List.mem_cons, List.mem_range'_1, List.not_mem_nil, or_false] at hj ⊢ <;> omega))

/-- A variable inside the lists of AP for ELL-1. -/
macro "inO" : tactic => `(tactic| (simp only [List.mem_cons, List.mem_range'_1, List.not_mem_nil, or_false] <;>
  omega))

/-- The scalar instructions of a block of ELL-1 are well formed. -/
macro "one_ok" : tactic => `(tactic| (simp only [oneC1, oneC2, oneC3, List.all_cons, List.all_nil, SI.ok,
  Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; (repeat' apply And.intro) <;> lay))

/-- A scalar outside the destinations of a block of ELL-1. -/
macro "one_nd" : tactic => `(tactic| (simp only [oneC1, oneC2, oneC3, List.map_cons, List.map_nil, SI.dst] <;>
  nmem_tac))

end AdversarialBco.Poly.AP
