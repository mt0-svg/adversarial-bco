/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Poly.Df2Oracle
public import AdversarialBco.Poly.MachVL

@[expose] public section

/-!
# The subroutine AP in VL: the Euclidean norm

`oNorm x = 0 ↔ x = 0` (`oNorm_eq_zero_iff`).
-/

namespace AdversarialBco.Poly.AP

open AdversarialBco AdversarialBco.RealRAM AdversarialBco.Poly.Mach AdversarialBco.Poly.Mach.VL Matrix

variable {d : ℕ} {L : Layout} {w : World d} {memQ : Cmd}

/-! ## Layout and frames -/


/-- Membership of offsets in the lists of a piece. -/
macro "mem_tac" : tactic =>
  `(tactic| (intro i hi; simp only [apN, apS, apA, List.mem_cons, List.mem_append, List.mem_range'_1,
    List.not_mem_nil, or_false] at hi ⊢; all_goals (clear * - hi; omega)))


set_option hygiene false in
/-- The facts of the layout `hp` in the context, for `omega`. -/
macro "layout_facts" : tactic =>
  `(tactic| (
    have _hnN := hp.nN
    have _hnS := hp.nS
    have _hnA := hp.nA
    have _hdv := hp.dv
    have _hone := hp.one
    have _ha0 := hp.a0
    have _hP := hp.P
    have _hw := hp.w
    have _hout := hp.out
    have _hqv := hp.qv
    have _hr := hp.r
    have _hR := hp.R
    have _he := hp.e
    have _hok := hp.ok
    have _hqo := hp.qo))

set_option hygiene false in
/-- Arithmetic on the layout: `omega` with at most one disjunctive fact of `hp`. -/
macro "lay" : tactic => `(tactic| first
  | omega
  | (have := hp.dvB; omega) | (have := hp.oneB; omega) | (have := hp.a0B; omega) | (have := hp.PB; omega)
  | (have := hp.wB; omega) | (have := hp.qvB; omega) | (have := hp.rB; omega) | (have := hp.RB; omega)
  | (have := hp.eB; omega) | (have := hp.qva0; omega) | (have := hp.qvP; omega) | (have := hp.qvw; omega)
  | (have := hp.qoB; omega))

/-- An offset outside the lists of a piece. -/
macro "nmem_tac" : tactic =>
  `(tactic| (simp only [List.mem_cons, List.mem_append, List.mem_range'_1, List.not_mem_nil, or_false, not_or,
    not_and, not_lt]; (repeat' apply And.intro); all_goals lay))


/-! ## The gauge value -/

theorem oNorm_eq_zero_iff {x : Fin d → ℝ} : oNorm x = 0 ↔ x = 0 := by
  have hnn : (0 : ℝ) ≤ x ⬝ᵥ x := by
    unfold dotProduct; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  unfold oNorm; rw [Real.sqrt_eq_zero hnn, dotProduct_self_eq_zero]

