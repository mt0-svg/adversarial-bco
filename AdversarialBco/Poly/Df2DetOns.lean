/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Poly.Df2DetSand

@[expose] public section

/-!
# DET, the regions of the calls, the statistic, and the online Newton step lemma with the defects

For a round `s ≤ τ`: the test region `R⁻ = Rm s` is `K_ε` at `s = 0` and the lower region of round `s - 1` after;
it lies in the region `Reg s` (so in the past ellipsoids and in `B_R`); `Rm`, `RmN` and `Rp` are closed and convex.
The statistic of the test is `Ξ = η T̂ - 2 Φ₀`. The online Newton step lemma with the defects ((U1)): if line μ was
accurate in the rounds `u < s`, then `η ĥqReg^κ ≤ pri + stab + 1` on `R⁻` of round `s`; each
Pythagorean defect is at most `1/(2n)` (`approx_min_pyth`, `defect_arith`).
-/

open Matrix MeasureTheory
open scoped Matrix

namespace AdversarialBco.Poly

open Layer2

theorem sum_Icc_one (f : ℕ → ℝ) (t : ℕ) : ∑ i ∈ Finset.Icc 1 t, f i = ∑ u ∈ Finset.range t, f (u + 1) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem sum_Ico_one (f : ℕ → ℝ) (t : ℕ) :
    ∑ i ∈ Finset.Ico 1 (t + 1), f i = ∑ u ∈ Finset.range t, f (u + 1) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_Ico_succ_top (by omega), ih, Finset.sum_range_succ]

theorem dot_sub_le {d : ℕ} {a b : Fin d → ℝ} {R : ℝ} (ha : oNorm a ≤ R) (hb : oNorm b ≤ R) :
    (a - b) ⬝ᵥ (a - b) ≤ 4 * R ^ 2 := by
  have h0 : ∀ v : Fin d → ℝ, 0 ≤ v ⬝ᵥ v := fun v => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hsq : ∀ v : Fin d → ℝ, oNorm v ≤ R → v ⬝ᵥ v ≤ R ^ 2 := fun v hv => by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hv 2; rwa [Real.sq_sqrt (h0 v)] at this
  have e : (a - b) ⬝ᵥ (a - b) + (a + b) ⬝ᵥ (a + b) = 2 * (a ⬝ᵥ a + b ⬝ᵥ b) := by
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, dotProduct_comm b a]; ring
  linarith [h0 (a + b), hsq a ha, hsq b hb]

namespace Df2Ctx

variable {d : ℕ} (c : Df2Ctx d) (π : Df2Path d)

/-- The test call of round `s` returns a point of its region within `eT` of the least value. -/
def AccT (s : ℕ) : Prop :=
  ∃ pt, c.tcall π s = some pt ∧ pt ∈ c.Rm π s ∧
    ∀ x ∈ c.Rm π s, ellF (c.Pn π s) (c.zz π s) pt ≤ ellF (c.Pn π s) (c.zz π s) x + c.eT

/-- Line μ of round `s`, from the test point `pt`, returns a point of `R⁺` within `eM` of the least value. -/
def AccM (s : ℕ) (pt : Fin d → ℝ) : Prop :=
  ∃ mu', c.mcall π s ((1 - c.p.sb) • pt) (c.p.sb * (1 - c.p.eps)) = some mu' ∧ mu' ∈ c.Rp π s ∧
    ∀ x ∈ c.Rp π s, ellF (c.Pn π s) (c.wmu π s) mu' ≤ ellF (c.Pn π s) (c.wmu π s) x + c.eM π s

/-- The point of line μ of round `u` is within `eM` of the least value over `R⁺`. -/
def ProjOK (u : ℕ) : Prop :=
  ∀ x ∈ c.Rp π u, ellF (c.Pn π u) (c.wmu π u) (c.st π (u + 1)).mu ≤ ellF (c.Pn π u) (c.wmu π u) x + c.eM π u

end Df2Ctx

end AdversarialBco.Poly
