/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Poly.MachVL
public import AdversarialBco.Poly.PgLemmas
public import AdversarialBco.Poly.Df2Run
public import AdversarialBco.Poly.MachAPBase

@[expose] public section

/-! # DF2-O in VL

The program of the learner DF2-O (`df2oPlay`, Df2Run.lean) in the variable language, in the layout `df2L`: naturals `0`
to `13` shared (`d, n, 1`, loop counters), `14` to `29` AP, `30` to `49` PG, `50` to `63` DF2; scalars `0` to `2` the
inputs `r₀, R₀, δ`, `3` to `127` DF2 (the parameters in `3` to `18`), `128` to `191` PG, `192` to `319` AP; arrays `0`,
`1` the positioning `μ, A`, `2` to `15` DF2, `16` to `47` AP, `48` to `79` PG, `80` to `95` DF2.

* `df2Params`: the parameters `df2oPar d n δ` into the scalars `3` to `18` and the natural `7`. -/

namespace AdversarialBco.Poly.Mach.VL

open AdversarialBco AdversarialBco.RealRAM AdversarialBco.Poly Matrix

variable {d : ℕ} {w : World d}

/-! ## The parameters -/

section blocks

variable (n : ℕ → ℕ) (f : ℕ → ℝ)

/-- The tactic of the block values: unfold the block, read the updates, normalize. -/
macro "par_val" : tactic => `(tactic| (
  simp only [sEval, List.foldl, SI.step, SI.dst, SI.val, Function.update_apply, Op2.eval, Op1.eval]
  norm_num [df2C0, df2oClam, Real.logb]
  try ring_nf
  try simp))

end blocks

end AdversarialBco.Poly.Mach.VL
