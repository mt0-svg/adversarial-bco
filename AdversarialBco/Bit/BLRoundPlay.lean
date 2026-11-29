/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Bit.BLRoundCtx

@[expose] public section

/-!
# Piece C, the play

The tracking lemma and E6: with `μ' = μ°` and `A' = (I + H) A°`,

    X' - X° = (1 - λ)(H A°ξ' + A°(ξ' - ξ)) + (λ - λ')(I + H) A°ξ',

so `|X' - X°| ≤ Λ^{1/2}(ℏ Ξ₁ + e_ξ) + 2^{-p-4} λ (1 + ℏ) Λ^{1/2} Ξ₁ = X̄`, from `|A°| ≤ Λ^{1/2}`, `|ξ| ≤ Ξ`,
`|ξ' - ξ| ≤ e_ξ ≤ 1`, `|H| ≤ hTr s ≤ ℏ`, `|λ' - λ| ≤ 2^{-p-4} λ`.
-/

namespace AdversarialBco.Bit.BLP.RC

open AdversarialBco.Poly
open AdversarialBco.Poly.LeanAp (oNorm_eq oNorm_add_le oNorm_sub_le oNorm_smul abs_dot_le oNorm_sq oNorm_nonneg)
open Matrix
open AdversarialBco.Bit.Asm (deltaBL)
open AdversarialBco.Poly.Layer2 (kTh)
open AdversarialBco.RealRAM (polytope)

variable {d : ℕ}

/-- The algebra of E6. -/
theorem play_diff (μ ξ' ξ : Fin d → ℝ) (A H : Matrix (Fin d) (Fin d) ℝ) (l l' : ℝ) :
    μ + (1 - l') • (((1 + H) * A) *ᵥ ξ') - (μ + (1 - l) • (A *ᵥ ξ)) =
      (1 - l) • (H *ᵥ (A *ᵥ ξ') + A *ᵥ (ξ' - ξ)) + (l - l') • (A *ᵥ ξ' + H *ᵥ (A *ᵥ ξ')) := by
  rw [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- E6 in norms. -/
theorem play_bound (a Ha b : Fin d → ℝ) (l l' L X1 ex h tq : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hll : |l - l'| ≤ tq / 16 * l) (hL : 0 ≤ L) (hav : oNorm a ≤ L * X1) (hHa : oNorm Ha ≤ h * (L * X1))
    (hb : oNorm b ≤ L * ex) (hh : 0 ≤ h) (hX : 0 ≤ X1) (htq : 0 ≤ tq) :
    oNorm ((1 - l) • (Ha + b) + (l - l') • (a + Ha)) ≤ L * (h * X1 + ex) + tq / 16 * l * (1 + h) * L * X1 := by
  have h1 := oNorm_add_le ((1 - l) • (Ha + b)) ((l - l') • (a + Ha))
  rw [oNorm_smul, oNorm_smul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - l)] at h1
  have h2 := oNorm_add_le Ha b
  have h3 := oNorm_add_le a Ha
  have hn1 := oNorm_nonneg (Ha + b)
  have hn2 := oNorm_nonneg (a + Ha)
  have hab : oNorm (Ha + b) ≤ L * (h * X1 + ex) := by nlinarith
  have hah : oNorm (a + Ha) ≤ (1 + h) * (L * X1) := by nlinarith
  have t1 : (1 - l) * oNorm (Ha + b) ≤ L * (h * X1 + ex) := by
    have : (1 - l) * oNorm (Ha + b) ≤ 1 * oNorm (Ha + b) := mul_le_mul_of_nonneg_right (by linarith) hn1
    linarith
  have t2 : |l - l'| * oNorm (a + Ha) ≤ tq / 16 * l * ((1 + h) * (L * X1)) :=
    mul_le_mul hll hah hn2 (by positivity)
  nlinarith

end AdversarialBco.Bit.BLP.RC
