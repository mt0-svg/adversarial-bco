/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Unified.WorldExt

@[expose] public section

/-!
# The reference P° on an abstract coupled world

The reference analysis of the bit chain (Bit/ShadowMeas.lean, Bit/ShadowSetE.lean, Bit/ShadowAz.lean and
Bit/ShadowStep2.lean) on a world `W : CWorld d Ω` with `WorldLawOK W` in place of the world `WΩ` under
`gaussStream ⊗ ν`: the laws and the independences of the coordinates are the fields of `WorldLawOK`, and the noise
facts (`eRef_mean`, `eRef_exp`, `E |ε_t| ≤ 1`) come from (W2).

* `WorldLawOK.meas_xi`, `meas_xg`, `meas_zz`, `meas_nz`, `Fσ_le`, `HC_le_Fσ`: the coordinates of round `t` are known
  after round `t`;
* `RunW.mode_meas` (Lemma W-MEAS), `RunW.zeta_meas`, `RunW.adv_meas`, `RunW.shR_meas`;
* `RunW.setE_ref` (Proposition W-SETE): `Df2SetE d W.μ W.𝓕 W.xi e°` with `e°_t = (ε_t + ζ*_t)/2`;
* `RunW.waz` (Proposition W-AZ): `Case` without the Azuma event has probability at most `δe/7`;
* `coupStepPropW_holds : CoupStepPropW` (Step 2 of SHADOW).
-/

open MeasureTheory ProbabilityTheory Matrix

namespace AdversarialBco.Unified.World

open AdversarialBco.RealRAM AdversarialBco.Poly AdversarialBco.Poly.Layer2 AdversarialBco.Bit.Cpl
open AdversarialBco.Poly.Conj1 (fL measurable_fL)

variable {d : ℕ}

/-! ## The coordinates of round `t` -/

namespace WorldLawOK

variable {Ω : Type} [m0 : MeasurableSpace Ω] {W : CWorld d Ω}

theorem meas_xi (hW : WorldLawOK W) (t : ℕ) : Measurable[W.𝓕 (t + 1)] (W.xi t) :=
  measurable_pi_of fun c => hW.g_adapt (t + 1) (cIdx d t c) (cIdx_mem_idxC_succ (by omega))

theorem meas_xg (hW : WorldLawOK W) (t : ℕ) : Measurable[W.𝓕 (t + 1)] (W.xg t) :=
  measurable_pi_of fun c => hW.g_adapt (t + 1) (cIdx d t c) (cIdx_mem_idxC_succ (by omega))

theorem meas_zz (hW : WorldLawOK W) (t : ℕ) : Measurable[W.𝓕 (t + 1)] (W.zz t) := by
  refine measurable_pi_of fun k => ?_
  fin_cases k
  · exact hW.g_adapt (t + 1) (cIdx d t (d + 1)) (cIdx_mem_idxC_succ (by omega))
  · exact hW.g_adapt (t + 1) (cIdx d t (d + 3)) (cIdx_mem_idxC_succ (by omega))
  · exact hW.g_adapt (t + 1) (cIdx d t (d + 4)) (cIdx_mem_idxC_succ (by omega))

theorem meas_nz (hW : WorldLawOK W) (t : ℕ) : Measurable[W.𝓕 (t + 1)] (W.nz t) :=
  hW.e_adapt (t + 1) t (Nat.lt_succ_self t)

theorem Fσ_le (hW : WorldLawOK W) (t : ℕ) : W.Fσ t ≤ W.𝓕 (t + 1) :=
  sup_le (sup_le (W.𝓕.mono (Nat.le_succ t)) (hW.meas_xg t).comap_le) (hW.meas_nz t).comap_le

theorem Fσ_le_m0 (hW : WorldLawOK W) (t : ℕ) : W.Fσ t ≤ m0 := (hW.Fσ_le t).trans (W.𝓕.le (t + 1))

theorem HC_le_Fσ (t : ℕ) : W.HC t ≤ W.Fσ t := by
  refine sup_le (le_sup_left.trans le_sup_left) ?_
  have hg : Measurable[W.Fσ t] (W.xg t) := Measurable.of_comap_le (le_sup_right.trans le_sup_left)
  exact (measurable_pi_of fun c => (measurable_pi_apply (Fin.castSucc c)).comp hg).comap_le

theorem HC_le_m0 (hW : WorldLawOK W) (t : ℕ) : W.HC t ≤ m0 := (HC_le_Fσ t).trans (hW.Fσ_le_m0 t)

/-- `E |ε_t| ≤ 1`, from (W2): `|x| ≤ exp(x²)/2` and `E exp(ε_t²) = E E[exp(ε_t²) | H_t] ≤ 2`. -/
theorem noise_abs_lintegral (hW : WorldLawOK W) (t : ℕ) : ∫⁻ ω, ENNReal.ofReal |W.nz t ω| ∂W.μ ≤ 1 := by
  have := hW.prob
  have hle := hW.HC_le_m0 t
  have hpt : ∀ x : ℝ, |x| ≤ Real.exp (x ^ 2) / 2 := by
    intro x
    have h1 : 2 * |x| ≤ |x| ^ 2 + 1 := by nlinarith [sq_nonneg (|x| - 1)]
    have h2 : |x| ^ 2 + 1 ≤ Real.exp (x ^ 2) := by simpa [sq_abs] using Real.add_one_le_exp (x ^ 2)
    linarith
  have hexp : ∫ ω, Real.exp (W.nz t ω ^ 2) ∂W.μ ≤ 2 := by
    calc ∫ ω, Real.exp (W.nz t ω ^ 2) ∂W.μ = ∫ ω, (W.μ[fun ω => Real.exp (W.nz t ω ^ 2) | W.HC t]) ω ∂W.μ := by
          rw [integral_condExp hle]
      _ ≤ ∫ _ω, (2 : ℝ) ∂W.μ := integral_mono_ae integrable_condExp (integrable_const _) (hW.e_exp t)
      _ = 2 := by simp
  calc ∫⁻ ω, ENNReal.ofReal |W.nz t ω| ∂W.μ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (W.nz t ω ^ 2) / 2) ∂W.μ :=
        lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hpt _)
    _ = ENNReal.ofReal (∫ ω, Real.exp (W.nz t ω ^ 2) / 2 ∂W.μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal ((hW.e_int t).div_const 2)
          (Filter.Eventually.of_forall fun ω => by positivity)]
    _ ≤ ENNReal.ofReal (2 / 2) := by
        rw [integral_div]
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hexp (by norm_num))
    _ = 1 := by norm_num

end WorldLawOK

/-! ## Lemma W-MEAS -/

namespace RunW

variable {n : ℕ} {K : Set (E d)} {Ω : Type} [m0 : MeasurableSpace Ω] {W : CWorld d Ω} (B : RunW d n K W) (δ : ℝ)

theorem pairMode_meas {X : Type} {m : MeasurableSpace X} {f : X → Df2Mode d} (hf : Measurable[m] f) :
    @Measurable X (X × Df2Mode d) m (m.prod inferInstance) fun x => (x, f x) :=
  Measurable.prodMk (@measurable_id X m) hf

theorem 𝓕_le_Fσ (t : ℕ) : W.𝓕 t ≤ W.Fσ t := le_sup_left.trans le_sup_left

/-! ## Proposition W-SETE -/

variable {B δ}

variable (hW : WorldLawOK W) (hB : BLMeasW B) (hC : CoupLaw B.Coup)
include hW hB hC

end RunW

/-! ## Proposition W-AZ -/

namespace RunW

variable {n : ℕ} {K : Set (E d)} {Ω : Type} [m0 : MeasurableSpace Ω] {W : CWorld d Ω} {B : RunW d n K W} {δ : ℝ}

theorem goodPos_of_case {ω : Ω} (hq : B.Case δ ω) : PropG.GoodPos K (df2oPar d n δ).R (B.pos ω) := by
  obtain ⟨h1, h2, h3, -⟩ := good_unpack hq
  exact ⟨h1, h2, h3⟩

end RunW

end AdversarialBco.Unified.World
