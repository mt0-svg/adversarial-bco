/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Poly.Df2DetOns

@[expose] public section

/-!
# DET, the sizes on the event G and the guards Z and W

For a round `s ≤ τ`, on G: `|u_s|² ≤ X/δ_e` with `X = (32/9) d log(1/δ_e)`, `‖ŝ''_s‖ ≤ M₁`,
`|ĝ_s| ≤ (L/(2ε)) κ₀^{1/2} (X/δ_e)^{1/2}`; the gradient of `Φ'` at a point of `B_R` is at most `R/δ_e²`
(the inner-ball lemma (ii)); the lemma of the centre of the test (`|z_s| ≤ R/δ_e³`, the guard Z does not act) and the
bound of the
Newton point of line μ (the guard W does not act).
-/

open Matrix MeasureTheory
open scoped Matrix

namespace AdversarialBco.Poly

open Layer2

theorem oNorm_add_le' {d : ℕ} (u v : Fin d → ℝ) : oNorm (u + v) ≤ oNorm u + oNorm v :=
  (oNorm_tri u v 0 ∅ fun _ => 0).1

theorem oNorm_smul' {d : ℕ} (a : ℝ) (u : Fin d → ℝ) : oNorm (a • u) = |a| * oNorm u :=
  (oNorm_tri u u a ∅ fun _ => 0).2.1

theorem oNorm_sum_le' {d : ℕ} (F : Finset ℕ) (w : ℕ → Fin d → ℝ) :
    oNorm (∑ i ∈ F, w i) ≤ ∑ i ∈ F, oNorm (w i) :=
  (oNorm_tri (0 : Fin d → ℝ) 0 0 F w).2.2

theorem oNorm_sub_le' {d : ℕ} (u v : Fin d → ℝ) : oNorm (u - v) ≤ oNorm u + oNorm v := by
  have := oNorm_add_le' u ((-1 : ℝ) • v)
  rwa [oNorm_smul', abs_neg, abs_one, one_mul, neg_one_smul, ← sub_eq_add_neg] at this

theorem oNorm_nonneg' {d : ℕ} (v : Fin d → ℝ) : 0 ≤ oNorm v := Real.sqrt_nonneg _

end AdversarialBco.Poly
