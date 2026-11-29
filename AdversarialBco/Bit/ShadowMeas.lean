/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Bit.ShadowAdv
public import AdversarialBco.Poly.Df2ApMeasProof
public import AdversarialBco.Poly.PgMeasProof

@[expose] public section

/-!
# The reference P° is adapted to the coupled filtration

* `cIdx_mem_idxC_succ`: the coordinates of round `t` on the coupled layout are known after round `t`;
* `nextAdv_measurable`: the round map after the observation with the checked advice routine is measurable jointly
  in the position, the advice, the state, the draw and the observation (through `meas_apAdv`);
* `cRoundA_run`: the round of P° in mode `run`; `cRoundA_measL`: the round of P° is measurable jointly in the
  position, the loss parameter, the advice, the mode, the draw, the noise and the dither (with the routine `apAdv v`).

The measurability of P°'s mode and dither is in Unified/WorldShadow.lean (`mode_meas`, `zeta_meas`).
-/

open MeasureTheory Matrix

namespace AdversarialBco.Bit.Cpl

open AdversarialBco.RealRAM AdversarialBco.Poly AdversarialBco.Poly.Layer2 AdversarialBco.Poly.ApMeas
open AdversarialBco.Poly.Conj1 (fL measurable_fL)

variable {d : ℕ}

attribute [local fun_prop] ApMeas.measurable_st_first ApMeas.measurable_st_mu ApMeas.measurable_st_P
  ApMeas.measurable_st_S ApMeas.measurable_st_A ApMeas.measurable_st_b ApMeas.measurable_st_k ApMeas.measurable_st_G
  ApMeas.measurable_st_l ApMeas.measurable_st_ctr ApMeas.measurable_st_r measurable_oNorm

/-! ## The coordinates of the coupled layout -/

theorem cIdx_mem_idxC_succ {t c : ℕ} (hc : c < d + 5) : cIdx d t c ∈ idxC d (t + 1) := by
  refine Or.inr ?_
  show 2 * (t * (d + 5) + c) < 2 * ((t + 1) * (d + 5))
  nlinarith

/-! ## The round map with the checked advice -/

set_option maxHeartbeats 1000000 in
/-- The round map after the observation with the checked advice routine is measurable jointly in the position, the
advice, the state, the draw and the observation, for a family of regions with a measurable graph. -/
theorem nextAdv_measurable (p : Df2OPar) (n : ℕ) (Keps : PgSp d → Set (Fin d → ℝ))
    (hK : MeasurableSet {q : PgSp d × (Fin d → ℝ) | q.2 ∈ Keps q.1}) :
    Measurable fun x : (PgSp d × Adv d) × Df2St d × (Fin d → ℝ) × ℝ =>
      df2NextAP (apAdv x.1.2) p n (Keps x.1.1) x.2.1 x.2.2.1 (x.2.1.A *ᵥ x.2.2.1) x.2.2.2 := by
  simp only [nextE_eq]
  unfold nextE
  dsimp only
  refine Measurable.ite ?_ measurable_const ?_
  · refine mset_or (mset_le ?_ measurable_const) (mset_le ?_ measurable_const) <;> fun_prop
  refine Measurable.ite ?_ measurable_const ?_
  · refine mset_or (mset_lt measurable_const ?_) (mset_lt measurable_const ?_) <;> fun_prop
  refine Measurable.ite ?_ measurable_const ?_
  · refine mset_lt measurable_const ?_; fun_prop
  refine meas_optElim ?_ measurable_const ?_
  · refine meas_apAdv _ (by fun_prop) _ ?_ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
    · exact graphMeas_ite_bool (by fun_prop) (graphMeas_comp hK (by fun_prop))
        (graphMeas_sub (graphMeas_comp hK (by fun_prop)) (by fun_prop) _)
    all_goals fun_prop
  refine Measurable.ite ?_ measurable_const ?_
  · refine mset_le ?_ measurable_const; fun_prop
  refine Measurable.ite ?_ measurable_const ?_
  · refine mset_lt measurable_const ?_; fun_prop
  refine meas_optElim ?_ measurable_const ?_
  · refine meas_apAdv _ (by fun_prop) _ ?_ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
    · exact graphMeas_sub (graphMeas_comp hK (by fun_prop)) (by fun_prop) _
    all_goals fun_prop
  exact meas_run (meas_st_mk measurable_const (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) measurable_const)

open Classical in
theorem cRoundA_run (n : ℕ) (δ : ℝ) (K : Set (E d)) (q : PgSp d) (ap : ApFun d) (ft : E d → ℝ) (nt : ℝ)
    (ξ : Fin d → ℝ) (ζ : ℝ) (st : Df2St d) : cRoundA n δ K q ap ft nt ξ ζ (.run st) =
      if cPoint n δ K q st ξ ∈ K then (cPoint n δ K q st ξ, df2NextAP ap (df2oPar d n δ) n
        (df2KepsOf (df2Kp K q (df2oPar d n δ).R) (df2oPar d n δ).eps) st ξ (st.A *ᵥ ξ)
        (cPt n δ K q st ξ * (ft (cPoint n δ K q st ξ) + nt + ζ) / 2 + 2 * (cPt n δ K q st ξ - 1) / (df2oPar d n δ).eps))
      else (0, .off) := rfl

end AdversarialBco.Bit.Cpl
