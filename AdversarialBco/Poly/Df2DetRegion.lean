/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Poly.Df2DetRound

@[expose] public section

/-!
# DET, the region

The paper's subsection on the region on the run, for the rounds up to `τ`: Lemma DQ in the form `|Ω̂_t - Ω_t| ≤ dev'`,
the monotonicity lemma and
the region proposition (`inc2_at`: `μ_t` is in the region `Reg t = {y ∈ K_ε : Φ_t(y) ≤ c₁ ρ}` and the region lies in the
past ellipsoids). DF2 counts the rounds from 1: its `μ_i`, `P_i` are `muD i`, `PD i` here, its `S_t` is `SD t`
(`SD (t + 1) = SS t`), and the bonus `Ω̂_t` sums the rounds `u < t` (`OmH t`). The true bonus is frozen after `τ`
(`OmTc`), so that it is nonnegative and nondecreasing at every index, as INC2 asks.
-/

open Matrix MeasureTheory
open scoped Matrix

namespace AdversarialBco.Poly

open Layer2

namespace Df2Ctx

variable {d : ℕ} (c : Df2Ctx d) (π : Df2Path d)

/-- The region of round `t`, `{y ∈ K_ε : Φ_t(y) ≤ c₁ ρ}` (DF2's `R_{t+1}`). -/
def Reg (t : ℕ) : Set (Fin d → ℝ) := {y | y ∈ c.Keps ∧ c.Phi π t y ≤ c.p.c1 * c.p.rho}

/-- The centre of DF2's round `i ≥ 1`. -/
noncomputable def muD (i : ℕ) : Fin d → ℝ := (c.st π (i - 1)).mu

/-- The precision of DF2's round `i ≥ 1`. -/
noncomputable def PD (i : ℕ) : Matrix (Fin d) (Fin d) ℝ := (c.st π (i - 1)).P

/-- The radius of the past ellipsoids, `r = 1/(2 L λ²)`. -/
noncomputable def rS : ℝ := 1 / (2 * c.p.Le * c.p.lam ^ 2)

/-- DF2's past ellipsoids `S_t` (rounds `1, ..., t`). -/
def SD (t : ℕ) : Set (Fin d → ℝ) := df2S (c.muD π) (c.PD π) c.rS t

/-- The true bonus frozen after `T` rounds. -/
noncomputable def OmTc (T t : ℕ) (y : Fin d → ℝ) : ℝ := c.OmT π (min t T) y

theorem muD_succ (t : ℕ) : c.muD π (t + 1) = (c.st π t).mu := by simp [muD]

theorem PD_succ (t : ℕ) : c.PD π (t + 1) = (c.st π t).P := by simp [PD]

theorem OmH_succ (s : ℕ) (y : Fin d → ℝ) :
    c.OmH π (s + 1) y = c.OmH π s y + c.p.eta * c.p.kap / 2 * df2Sq (c.shh π s) (y - (c.st π s).mu) := by
  unfold OmH; rw [Finset.sum_range_succ]; ring

theorem OmH_succ_self (s : ℕ) : c.OmH π (s + 1) (c.st π s).mu = c.OmH π s (c.st π s).mu := by
  rw [OmH_succ, sub_self]; unfold df2Sq; simp

theorem OmT_succ (s : ℕ) (y : Fin d → ℝ) :
    c.OmT π (s + 1) y = c.OmT π s y + c.p.eta * c.p.kap / 2 * df2Sq (c.sHess π s) (y - (c.st π s).mu) := by
  unfold OmT; rw [Finset.sum_range_succ]; ring

theorem phi_quad (P : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (k : ℝ) (y : Fin d → ℝ) :
    df2Phi P b k y = df2Quad k (-b) P y := by
  unfold df2Phi df2Quad df2Sq; rw [neg_dotProduct]; ring

end Df2Ctx

end AdversarialBco.Poly
