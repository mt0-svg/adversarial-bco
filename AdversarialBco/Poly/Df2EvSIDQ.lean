/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Poly.Df2EvSILQ

@[expose] public section

/-!
# The event DQ: levels and arithmetic

DF Lemma DQ on setting (E) bounds `μ(G ∩ ¬DQ)` by `δ_e/8`: for a point `c` of a net of `B_R` at scale `δ⁴`, the
increments `Y_s phiH_s - hᵀ s''_s(μ_s) h = hᵀ (ŝ''_s - s''_s(μ_s)) h` with `h = c - μ_s` go to `lemmaU_setE` with the
direction `phiH (· - μ)`; up to `τ` their second moments sum to at most `VD` and they are at most `RD`, and
`|vᵀ (ŝ'' - s'') v| ≤ KD |v|²`. This file holds the levels (`tailD`, `VD`, `RD`, `KD`), the quadratic forms, the
growth of the direction (`phiH_growth`) and the arithmetic of the lemma (`dq_arith`).
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Matrix

namespace AdversarialBco.Poly.EvSI

open Layer2

variable {d : ℕ}

/-! ## Quadratic forms -/

theorem sqrt_dot_add_le (a b : Fin d → ℝ) :
    Real.sqrt ((a + b) ⬝ᵥ (a + b)) ≤ Real.sqrt (a ⬝ᵥ a) + Real.sqrt (b ⬝ᵥ b) := by
  rw [← norm_toLp, ← norm_toLp, ← norm_toLp, WithLp.toLp_add]
  exact norm_add_le _ _

theorem df2Sq_sub (A B : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    df2Sq (A - B) v = df2Sq A v - df2Sq B v := by
  unfold df2Sq; rw [sub_mulVec, dotProduct_sub]

/-- For a symmetric `M`, `aᵀ M a - bᵀ M b = (a - b)ᵀ M (a + b)`. -/
theorem sq_sub_sq (M : Matrix (Fin d) (Fin d) ℝ) (hM : Mᵀ = M) (a b : Fin d → ℝ) :
    df2Sq M a - df2Sq M b = (a - b) ⬝ᵥ (M *ᵥ (a + b)) := by
  have hs : b ⬝ᵥ (M *ᵥ a) = a ⬝ᵥ (M *ᵥ b) := by
    rw [dotProduct_mulVec, ← hM, vecMul_transpose, hM, dotProduct_comm]
  unfold df2Sq
  rw [mulVec_add, dotProduct_add, sub_dotProduct, sub_dotProduct, hs]
  ring

/-- `vᵀ (c (u uᵀ - P)) v = c ((u ⬝ v)² - vᵀ P v)`. -/
theorem df2Sq_rank_one (k : ℝ) (u : Fin d → ℝ) (P : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    df2Sq (k • (vecMulVec u u - P)) v = k * ((u ⬝ᵥ v) ^ 2 - df2Sq P v) := by
  unfold df2Sq
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, sub_mulVec, dotProduct_sub, vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_smul, smul_eq_mul, dotProduct_comm v u]
  ring

end AdversarialBco.Poly.EvSI
