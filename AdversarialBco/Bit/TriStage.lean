/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Bit.TriSamp2
public import AdversarialBco.Bit.ShadowIface

@[expose] public section

/-!
# The stages of TRI-OGD: the sampler's block and the good stages

`triBg d = 4 k_g`, the coins of one block of the sampler (`triBg_ge`: at least `8`), and `TriStageGood`, what holds
after the first `i` stages: a good position for `K ∩ triCube c (2^{i+1} r0)` at the radius `36.4 d λ(ρ_h)`. The
stages of TRI-OGD-O (Unified/PosStage.lean) are stated with them.
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.Frobenius

namespace AdversarialBco.Bit

open AdversarialBco.Poly

open AdversarialBco.Poly

variable {d : ℕ}

/-! ## The stages -/

/-- `B_g = 4 k_g`, the coins of one block of the sampler. -/
noncomputable def triBg (d : ℕ) : ℕ := 4 * triKg d

/-- What holds after the first `i` stages: nothing after none; after stage `i`, a good position for
`K ∩ triCube c (2^{i+1} r0)` at the radius `36.4 d λ(ρ_h)`. -/
def TriStageGood (K : Set (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d)) (r0 : ℝ) :
    ℕ → PgSp d → Prop
  | 0, _ => True
  | i + 1, P => PgGood d (K ∩ triCube c (2 ^ (i + 1) * r0)) (36.4 * d * pgLam (triRh d)) (some P)

theorem triBg_ge (d : ℕ) : 8 ≤ triBg d := by
  have := le_max_left 2 (Nat.clog 2 ⌈16 * triB d * (d + 1) * d * (8 * d + 2) / triElo d⌉₊)
  unfold triBg triKg; omega

end AdversarialBco.Bit
