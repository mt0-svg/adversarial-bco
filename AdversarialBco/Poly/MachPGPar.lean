/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Poly.MachVL
public import AdversarialBco.Poly.PgProcProof

@[expose] public section

/-!
# Procedure PG in VL: the rules of the straight-line parameter code

The tactics `pg_val` and `pg_unfold`, which read off the blocks of scalar instructions of the parameter code (parts A
to D).
-/

open AdversarialBco AdversarialBco.RealRAM AdversarialBco.Poly AdversarialBco.Poly.Mach AdversarialBco.Poly.Mach.VL
  Matrix

namespace AdversarialBco.Poly.PG

variable {d : ℕ} {L : Layout} {w : World d}

/-- The tactic of the block values: unfold the block, read the updates, decide the index equalities. -/
macro "pg_val" : tactic => `(tactic| (
  simp only [sEval, List.foldl, SI.step, SI.dst, SI.val, Function.update_apply, Op2.eval, Op1.eval]
  simp))

/-- The blocks of a list of scalar instructions unfolded to their instructions. -/
macro "pg_unfold" : tactic => `(tactic| simp only [pgParAL, pgParBL, pgParC1L, pgRhoL, pgA1, pgA2, pgA3, pgA4, pgA5,
  pgA6, pgB1, pgB2, pgB3, pgB4, pgB5, pgC1, pgC2, pgC3, pgC4, pgD1, pgD2, pgD3, List.cons_append, List.nil_append])

end AdversarialBco.Poly.PG
