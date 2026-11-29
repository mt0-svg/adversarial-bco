/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Unified.AsmRunMeas

@[expose] public section

/-!
# (O4-M) for BL-O's record (`MeasRecO`)

`measRecO : MeasRecO`, on the oracle machine on the extension, with the lemmas of Bit/BLRecMeas.lean.

* The shift and the advice of a round `t < n` are written at fixed discrete data (BL-O's configuration, position,
  mode, draw, play and reading) as functions of the loss parameter of round `t`, the world's draw, noise and coupling
  coordinates and P°'s mode (`shGO`, `advGO`; `shO_eqG`, `advO_eqG`); the loss at BL-O's play is `fL` at the play,
  which lies in the interior of `K` (`playIntO`). At fixed discrete data they are measurable (`shGO_meas`,
  `advGO_meas`): `fL` is jointly measurable in the loss parameter and the point (`measurable_fL`), and P°'s gauge is
  continuous in the run case (`gauge_kThO_meas`).
* The discrete data of round `t` are functions of the coins below `D' t` (the shift) or `D (t + 1)` (the advice) and
  of the readings of the rounds `< t` (`< t + 1`) (`run_congr`), which are known at `F*_t` (`ExtOK.coin_play`,
  `reads_meas`) and before round `t + 1` (`ExtOK.coin_adapt`, `reads_meas`); `measurable_param` concludes.
* From round `n` on the shift and the advice are constant.
-/

open MeasureTheory
open scoped Matrix

namespace AdversarialBco.Unified.Asm

open AdversarialBco AdversarialBco.Poly AdversarialBco.Poly.Layer2 AdversarialBco.Bit.Cpl
open AdversarialBco.Unified.World AdversarialBco.Unified.BLO
open AdversarialBco.Bit.BLP (St Mode extC extC_pre measurable_param refX refPt refTest selT muOf cV refTest_meas
  selT_meas meas_shapeY)
open AdversarialBco.BitRAM (toE)
open AdversarialBco.BitRAMO (WorldO)
open AdversarialBco.Poly.Conj1 (fL measurable_fL)
open AdversarialBco.Bit.RQ (castP)

variable {d : ℕ}

/-! ## Measurability at fixed discrete data -/

section GenMeas

variable {n : ℕ} {δ : ℚ} {K : Set (E d)}

theorem refX_measO (P : Df2OPar) : Measurable fun y : Df2St d × (Fin d → ℝ) => refX P y.1 y.2 := by
  unfold refX
  have hmv : Measurable fun y : Df2St d × (Fin d → ℝ) => y.1.A *ᵥ y.2 :=
    (Continuous.matrix_mulVec continuous_fst continuous_snd).measurable.comp
      ((ApMeas.measurable_st_A.comp measurable_fst).prodMk measurable_snd)
  have hmu : Measurable fun y : Df2St d × (Fin d → ℝ) => y.1.mu := ApMeas.measurable_st_mu.comp measurable_fst
  fun_prop

section Run

variable (hd : 1 ≤ d) (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hc : RunCaseO d n δ) (hKc : IsClosed K)
  (hKv : Convex ℝ K)
include hd hn hδ0 hδ1 hc hKc hKv

omit hd hn hδ0 hδ1 hc hKc hKv in
theorem meas_shapeO {Y : Type*} [MeasurableSpace Y] {P L L' e : Y → ℝ} (hP : Measurable P) (hL : Measurable L)
    (hL' : Measurable L') (he : Measurable e) (c1 c3 c4 : ℝ) :
    Measurable fun y => ((c1 / P y - 1) * e y + (c1 * L' y - P y * L y + c3 - 4 * (P y - 1) / c4) / P y,
      c1 / P y) := by
  fun_prop

variable {Λ : Type} [MeasurableSpace Λ] {L : ℕ → Λ → E d → ℝ} (orc : (Fin d → ℚ) → ℕ → Bool) (t : ℕ)
  (hconv : ∀ l, ConvexOn ℝ K (L t l)) (hm : ∀ y ∈ interior K, Measurable fun l => L t l y)
include hconv hm

end Run

end GenMeas


end AdversarialBco.Unified.Asm
