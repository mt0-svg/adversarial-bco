/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Poly.MachAPEll
public import AdversarialBco.Poly.MachVL

@[expose] public section

/-!
# The subroutine AP in VL: the constants, the start, the end and the loop of ELL-cap

`runs_ellConstsCode` reads the constants `τ`, `ℓ₁`, `N`, `J`, `B` of `ellConsts` off the code, whose scalar blocks are
lists of scalar instructions (`sprogThen`, from `MachSI`); `runs_ellInitCode` the start `A = R² I`, `a = 0`;
`runs_ellFinalCode` the end; `runs_ellCapCode` the whole procedure, through the loop invariant
`ERel ((ellIt ..)^[t] start)`.
-/

namespace AdversarialBco.Poly.AP

open AdversarialBco AdversarialBco.RealRAM AdversarialBco.Poly.Mach AdversarialBco.Poly.Mach.VL Matrix

variable {d : ℕ} {L : Layout} {w : World d} {memQ : Cmd}

/-! ## The constants -/


/-- The tactic of the block values: unfold the block, read the updates, the index inequalities by `omega`. -/
macro "cons_val" : tactic => `(tactic| (
  simp (disch := omega) only [sEval, List.foldl_cons, List.foldl_nil, SI.step, SI.dst, SI.val,
    Function.update_self, Function.update_of_ne, Op2.eval, Op1.eval, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero, and_self, and_true, true_and]))


/-- Inclusion in the lists of the constants. -/
macro "subC" : tactic => `(tactic| (intro j hj; simp only [consN, consS, consC1, consC2, consC3, List.map_cons,
  List.map_nil, SI.dst, List.mem_cons, List.mem_range'_1, List.not_mem_nil, or_false] at hj ⊢ <;> omega))

/-- The scalar instructions of a block are well formed. -/
macro "cons_ok" : tactic => `(tactic| (simp only [consC1, consC2, consC3, List.all_cons, List.all_nil, SI.ok,
  Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; (repeat' apply And.intro) <;> lay))

/-- A scalar outside the destinations of a block. -/
macro "cons_nd" : tactic => `(tactic| (simp only [consC1, consC2, consC3, List.map_cons, List.map_nil, SI.dst] <;>
  nmem_tac))

/-! ## The start and the end -/


/-- Inclusion in the lists of the start. -/
macro "subI" : tactic => `(tactic| (intro j hj; simp only [initN, initS, initA, List.mem_cons, List.not_mem_nil,
  or_false] at hj ⊢ <;> omega))

/-! ## ELL-cap -/

/-- Inclusion in the lists of AP. -/
macro "subAP" : tactic => `(tactic| (intro j hj; simp only [apN, apS, apA, consN, consS, initN, initS, initA,
  stepS, stepA, List.mem_append, List.mem_cons, List.mem_range'_1, List.not_mem_nil, or_false] at hj ⊢ <;> omega))

end AdversarialBco.Poly.AP
