/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib
public import AdversarialBco.Bit.TriLeaves
public import AdversarialBco.Bit.HpSgd
public import AdversarialBco.Bit.NearMin

@[expose] public section

/-!
# The position theorem, the core

The core of the position theorem: rounded projected subgradient descent in the triangular chart on the box
`BX(r, a, b)` (Bit/TriLeaves.lean), from the position `(0, I)`, on independent draws: `triIter` the iterates, `triAvg`
their average, with `triIter_congr` and `tri_start_mem`. The theorem on the core, with a τ-subgradient field, is
`triCoreTau` (Unified/PosCore.lean).
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.Frobenius

namespace AdversarialBco.Bit

open AdversarialBco.Poly

variable {d : ℕ}


/-! ## The core -/

/-- The iterates of the core on the draws `y`: `x_0 = (0, I)`, `x_{t+1} = clip(x_t - s Ṽ(x_t; y_t))`. -/
noncomputable def triIter (r a b s : ℝ) (Vt : PgSp d → EuclideanSpace ℝ (Fin d) → PgSp d)
    (y : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → PgSp d
  | 0 => pgPack 0 1
  | t + 1 => triClip r a b (triIter r a b s Vt y t - s • Vt (triIter r a b s Vt y t) (y t))

/-- The output of the core: the average of the first `N` iterates. -/
noncomputable def triAvg (r a b s : ℝ) (Vt : PgSp d → EuclideanSpace ℝ (Fin d) → PgSp d)
    (y : ℕ → EuclideanSpace ℝ (Fin d)) (N : ℕ) : PgSp d :=
  (N : ℝ)⁻¹ • ∑ t ∈ Finset.range N, triIter r a b s Vt y t

/-- Two rounded subgradients that agree on the draws give the same iterates. -/
theorem triIter_congr (r a b s : ℝ) (Vt Vt' : PgSp d → EuclideanSpace ℝ (Fin d) → PgSp d)
    (y : ℕ → EuclideanSpace ℝ (Fin d)) (h : ∀ t x, Vt x (y t) = Vt' x (y t)) (t : ℕ) :
    triIter r a b s Vt y t = triIter r a b s Vt' y t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [triIter, ih, h]

/-- `(0, I)` is a point of the box when `a ≤ 1 ≤ b` and `0 ≤ r`. -/
theorem tri_start_mem (r a b : ℝ) (hr : 0 ≤ r) (ha : a ≤ 1) (hb : 1 ≤ b) :
    (pgPack 0 1 : PgSp d) ∈ triBox d r a b := by
  rw [tri_box_iff]
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i => ?_, fun i j hij => ?_⟩
  · simp [pgMu_pgPack, hr]
  · rw [pgMat_pgPack, Matrix.one_apply_ne hij.ne]
  · rw [pgMat_pgPack, Matrix.one_apply_eq]; exact ⟨ha, hb⟩
  · rw [pgMat_pgPack, Matrix.one_apply_ne hij.ne']; simp; linarith


end AdversarialBco.Bit
