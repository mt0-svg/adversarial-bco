/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Poly.MachPGPar
public import AdversarialBco.Poly.MachVL
public import AdversarialBco.Poly.PgProcProof
public import AdversarialBco.Poly.Df2Run
public import AdversarialBco.Poly.PgArithProof

@[expose] public section

/-! # The step bound of the code of PG: the parameters of a stage

The bounds that the step bound of PG-N (`kPGNS_boundL`, Conj1Arith/MachN/Bound.lean) reads: each parameter of a stage
(`ρ_i ≤ 26244 d²`, `N`, `n_T`, `j_b` by powers of `d`; `J`, `m_T` through `log (1/δ₁)` and the number of stages, at
most `2 (2 + log (R₀/r₀))`), and `log (1/δ₁) ≤ 15 + 4 log (2dn/δ)` (`pgb_rho_le` to `pgb_MT_le`, `pgb_stages_le`,
`pgb_delta1`); the bounds `PB` by a power of one variable `y` combine them, and `kPGpoly` is the step count of the
code with the step count of a stage as a variable.
-/

open AdversarialBco AdversarialBco.RealRAM AdversarialBco.Poly AdversarialBco.Poly.Mach AdversarialBco.Poly.Mach.VL

namespace AdversarialBco.Poly.PG

/-! ## Polynomial bounds by a power of one variable -/

macro "pb_tac" hy:term : tactic =>
  `(tactic| repeat (first
    | with_reducible apply PB.add $hy
    | with_reducible apply PB.mul
    | (apply PB.var; assumption)
    | with_reducible apply PB.const))

macro "pb_tac2" hy:term:max hS:term:max : tactic =>
  `(tactic| repeat (first
    | with_reducible apply PB.add $hy
    | with_reducible apply PB.mul
    | (apply PB.var; assumption)
    | exact $hS
    | with_reducible apply PB.const))


end AdversarialBco.Poly.PG
