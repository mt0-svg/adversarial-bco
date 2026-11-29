/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Poly.Df2DetW1

@[expose] public section

/-!
# DET, the restart-wrapper lemma at `τ` and the epoch

Lemma DF2-W: the restart-wrapper lemma with `K_eps` the
body, `K_τ = R⁻_τ` (the test region of round `τ`), `K_{τ+1} = R⁻_τ ∩ R⁻_{τ+1}`, `Ereg = eReg_τ(x)` for each
`x ∈ K_ε`, `σ_u = s_u(μ_u)`, `β = Ω_{τ+1}/η` and `Fire` the firing of the test at `τ`; (W1) from `Df2DetW1.lean`,
(W2) from the sandwich and the online Newton inequality, (W3) from Lemma DQ and the continuity of `Φ`, (W4s) and (W4c)
from the dichotomy lemma on `R⁻_τ` with `h = θ ρ`, `e = α ρ`, (W5) from the range of the surrogate on `K_ε`. The rows
R22, R24o
give the two conditions of the restart-wrapper lemma and R19o the level `ρ/η`. Then `epoch_ok`: the epoch either fires
at `τ` with
`eReg_τ ≤ 0` on `K_ε`, or runs to the horizon with `eReg_{m-1} ≤ ρ/η`.
-/

open Matrix
open scoped Matrix

namespace AdversarialBco.Poly

open Layer2

theorem convexOn_toLp {d : ℕ} {f : E d → ℝ} (hf : ConvexOn ℝ Set.univ f) {K : Set (Fin d → ℝ)}
    (hK : Convex ℝ K) : ConvexOn ℝ K (fun x => f (WithLp.toLp 2 x)) := by
  refine ⟨hK, fun x _ y _ a b ha hb hab => ?_⟩
  have := hf.2 (Set.mem_univ (WithLp.toLp 2 x)) (Set.mem_univ (WithLp.toLp 2 y)) ha hb hab
  simpa [WithLp.toLp_add, WithLp.toLp_smul] using this

theorem continuous_toLp' {d : ℕ} {f : E d → ℝ} (hf : Continuous f) : Continuous (fun x => f (WithLp.toLp 2 x)) :=
  hf.comp (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ))

namespace Df2Ctx

variable {d : ℕ} (c : Df2Ctx d) (π : Df2Path d)

noncomputable def wA1 : ℝ := 1 + d * c.p.Le / (c.p.lam * c.p.eta)
noncomputable def wA5 : ℝ := 1 + 10 / (c.p.lam * c.p.eps)

/-- `β = Ω_{τ+1}/η`. -/
noncomputable def wBeta (τ : ℕ) (y : Fin d → ℝ) : ℝ := c.OmT π (τ + 1) y / c.p.eta

/-- The losses of the restart-wrapper lemma, indexed from 1. -/
noncomputable def sW (u : ℕ) (x : Fin d → ℝ) : ℝ := c.surr π (u - 1) (WithLp.toLp 2 x)

noncomputable def sigW (u : ℕ) : ℝ := c.surr π (u - 1) (WithLp.toLp 2 (c.st π (u - 1)).mu)

theorem wrapS_eq (t : ℕ) (x : Fin d → ℝ) :
    wrapS (c.sW π) t x = ∑ u ∈ Finset.range t, c.surr π u (WithLp.toLp 2 x) := by
  unfold wrapS
  rw [sum_Icc_one (fun i => c.sW π i x)]
  simp only [sW, Nat.add_sub_cancel]

theorem wrapS_succ (t : ℕ) (x : Fin d → ℝ) : wrapS (c.sW π) (t + 1) x = c.SumS π t x := by
  rw [wrapS_eq]; rfl

theorem wrapReg_eq (t : ℕ) (y : Fin d → ℝ) : wrapReg (c.sW π) (c.sigW π) (t + 1) y = c.sReg π (t + 1) y := by
  unfold wrapReg
  rw [wrapS_eq, sum_Icc_one (c.sigW π)]
  unfold sReg
  rw [Finset.sum_sub_distrib]
  simp only [sigW, Nat.add_sub_cancel]

theorem sReg_eq (t : ℕ) (y : Fin d → ℝ) :
    c.sReg π (t + 1) y = ∑ u ∈ Finset.range (t + 1), c.surr π u (WithLp.toLp 2 (c.st π u).mu) - c.SumS π t y := by
  unfold sReg SumS; rw [Finset.sum_sub_distrib]

end Df2Ctx

end AdversarialBco.Poly
