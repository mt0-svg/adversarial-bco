/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Unified.AsmThr
public import AdversarialBco.Unified.BLOPos
public import AdversarialBco.Unified.BLOSep
public import AdversarialBco.Unified.BLOLocal
public import AdversarialBco.Unified.PosMain
public import AdversarialBco.Unified.SepMath

@[expose] public section

/-!
# (POS) for BL-O's record (`PosRecO`)

`posRecO : PosRecO` at `δpos = δ_BL/3 ≤ δ/4`, by this route:

* TRI-OGD-O in rationals is `triPosT` with the field `stSepR` (`posCastO`), whose vectors are SEP outputs at every
  good stage (`posSepO`) and which is measurable (`posFieldMeasO`); with `sepZero`, Theorem TRI-OGD-O against SEP
  outputs (`triPosT_bad_sep`) at `ℓ = ellPosO d n k_δ r0 R0 ≥ log(m_st/δpos)` bounds by `δpos` the probability under
  the fair coins that the position is not good at the radius `36.4 d λ(ρ_h)`, which is at most
  `R = 134 d (ln(2d + 2))^{1/2}` of `df2oPar` (`tri_par_stage`);
* the position of the record reads the coins of the environment below `K0O` only (`posLocalO`), which are known before
  round `0` on the extension (`ExtOK.coin_adapt`), so it is `𝓕 0`-measurable; its bad event is an event of the
  environment's coins, whose law is `coinStream` (`prob_ext`, `NoisyAdv.coin_law`).
-/

open MeasureTheory

namespace AdversarialBco.Unified.Asm

open AdversarialBco AdversarialBco.Poly AdversarialBco.Unified.World AdversarialBco.Unified.BLO
open AdversarialBco.BitRAM (toE coinStream)
open AdversarialBco.Bit.RQ (triMstQ castP)
open AdversarialBco.Uni (sepZero)

/-- `ℓ_pos ≥ log(m_st/δpos)` at `δpos = δ_BL/3`. -/
theorem ellPosO_ge (d n : ℕ) (δ r0 R0 : ℚ) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    Real.log (Bit.triMst (r0 : ℝ) (R0 : ℝ) / (dBL d n δ / 3)) ≤ ellPosO d n (kDel δ) r0 R0 := by
  have hm1 : 1 ≤ triMstQ r0 R0 := le_max_left _ _
  set k := kDel δ
  set m := triMstQ r0 R0
  set N := 3 * 2 ^ (19 + k) * (d * n) ^ 3 * m with hN
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : (Bit.triMst (r0 : ℝ) (R0 : ℝ) : ℝ) = (m : ℝ) := by rw [← Bit.RQ.triMst_eq]
  have heq : (Bit.triMst (r0 : ℝ) (R0 : ℝ) : ℝ) / (dBL d n δ / 3) = (N : ℝ) := by
    rw [hm, hN]
    unfold dBL deltaO
    push_cast
    rw [inv_pow]
    field_simp
    rfl
  have hN0 : (0 : ℝ) < N := by
    rw [hN]
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    push_cast
    positivity
  have hpow : (N : ℝ) ≤ 2 ^ ellPosO d n k r0 R0 := by
    have := Nat.le_pow_clog (by norm_num : 1 < 2) N
    exact_mod_cast this
  rw [heq]
  calc Real.log N ≤ Real.log (2 ^ ellPosO d n k r0 R0) := Real.log_le_log hN0 hpow
    _ = ellPosO d n k r0 R0 * Real.log 2 := by rw [Real.log_pow]
    _ ≤ ellPosO d n k r0 R0 := by
        have h2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        have h0 : (0 : ℝ) ≤ ellPosO d n k r0 R0 := Nat.cast_nonneg _
        nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

end AdversarialBco.Unified.Asm
