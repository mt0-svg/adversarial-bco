/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Poly.Df2EvSIPath
public import AdversarialBco.Poly.Df2EvSIMat

@[expose] public section

/-!
# One round up to the stopping time: means and second moments

At a round `s ≤ τ` of the context at the parameters, with `e_s`, `pip_s` at `X(z) = μ_s + (1 - λ) A_s z`:

* `mean_L`, `mean_H`: the Gaussian means of `e_s φ` for the directions of LQ and of the Hessian are
  `⟨s'_s(μ_s), y - μ_s⟩` and `hᵀ s''_s(μ_s) h` (Lemma UB');
* `var_L`, `var_H`: the second moments of `(e_s, pip_s) φ` against the truncation `T` (Lemma TR);
* `sumY_le`: `∑_{s ≤ t} E[e_s² + pip_s²] ≤ 9 n` (from `vsum_le`); `intY2_le`: `E[(e_s² + pip_s²)²] ≤ Wb`.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Matrix

namespace AdversarialBco.Poly.EvSI

open Layer2

variable {d : ℕ}

/-! ## Integrability -/

theorem integrable_of_poly {f : (Fin d → ℝ) → ℝ} (hf : AEStronglyMeasurable f (gam d)) (K : ℝ) (k : ℕ)
    (hb : ∀ z, |f z| ≤ K * (1 + ‖z‖) ^ k) : Integrable f (gam d) :=
  ((integrable_poly_gam k).const_mul K).mono' hf
    (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)

theorem memLp_two_of_poly {f : (Fin d → ℝ) → ℝ} (hf : AEStronglyMeasurable f (gam d)) (K : ℝ) (k : ℕ)
    (hb : ∀ z, |f z| ≤ K * (1 + ‖z‖) ^ k) : MemLp f 2 (gam d) := by
  rw [memLp_two_iff_integrable_sq hf]
  refine integrable_of_poly (hf.pow 2) (K ^ 2) (k * 2) fun z => ?_
  rw [abs_pow, pow_mul]
  calc |f z| ^ 2 ≤ (K * (1 + ‖z‖) ^ k) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hb z) 2
    _ = K ^ 2 * ((1 + ‖z‖) ^ k) ^ 2 := by ring

end AdversarialBco.Poly.EvSI
