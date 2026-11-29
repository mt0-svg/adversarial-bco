/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Bit.BLRoundCtx
public import AdversarialBco.Bit.BLRoundAlg
public import AdversarialBco.Bit.BLRoundPlay
public import AdversarialBco.Bit.BLEngLeaves

@[expose] public section

/-!
# Piece C, part C1: BL's round arithmetic against P°'s update

The real lemmas behind BL's round arithmetic against P°'s update of round `s` (E2 to E11, E16's `Δ_q`): the rounding
errors (`rndV_err`, `rndM_err`), the factor (`fac_mul`, `fac_vec_err`), `dot_sq_diff`, `inc_g`, `ynu`, `dc_real`
(E3 (i)), `q_diff` and `PP_err`.
-/

namespace AdversarialBco.Bit.BLP.RC

open AdversarialBco.Poly
open AdversarialBco.Poly.LeanAp (oNorm_eq oNorm_add_le oNorm_sub_le oNorm_smul abs_dot_le oNorm_sq oNorm_nonneg
  oNorm_neg oNorm_sub_comm)
open AdversarialBco.Poly.Layer2 (kTh)
open AdversarialBco.Bit.Asm (deltaBL)
open AdversarialBco.RealRAM (polytope)
open AdversarialBco.BitRAM (toE)
open Matrix

variable {d : ℕ}

/-! ## Generic tools -/

theorem rndV_err (k : ℕ) (v : Fin d → ℚ) : oNorm (cV (rndV k v) - cV v) ≤ Real.sqrt d * (1 / 2 ^ (k + 1)) :=
  oNorm_le_of_abs_le _ _ fun i => by simpa [cV, rndV] using rnd_err_real k (v i)

theorem rndM_err (k : ℕ) (M : Matrix (Fin d) (Fin d) ℚ) : opN (cM (rndM k M) - cM M) ≤ d * (1 / 2 ^ (k + 1)) :=
  opN_le_of_abs_le _ _ fun i j => by simpa [cM, rndM] using rnd_err_real k (M i j)

theorem fac_mul (A : Matrix (Fin d) (Fin d) ℝ) (ξ : Fin d → ℝ) (s1 s2 : ℝ) :
    s1 • A + s2 • vecMulVec (A *ᵥ ξ) ξ = A * (s1 • (1 : Matrix (Fin d) (Fin d) ℝ) + s2 • vecMulVec ξ ξ) := by
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
  congr 2
  ext i j
  simp [vecMulVec_apply, Matrix.mul_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]

theorem dot_sq_diff (x y : Fin d → ℝ) : |x ⬝ᵥ x - y ⬝ᵥ y| ≤ (oNorm x + oNorm y) * oNorm (x - y) := by
  have e : x ⬝ᵥ x - y ⬝ᵥ y = (x - y) ⬝ᵥ (x + y) := by
    simp only [sub_dotProduct, dotProduct_add]; rw [dotProduct_comm y x]; ring
  rw [e]
  refine (abs_dot_le _ _).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (oNorm_add_le x y) (oNorm_nonneg _)

theorem inc_g (y' y0 U Du : ℝ) (u' u0 : Fin d → ℝ) (hu' : oNorm u' ≤ U) (hdu : oNorm (u' - u0) ≤ Du) :
    oNorm (y' • u' - y0 • u0) ≤ |y' - y0| * U + |y0| * Du := by
  have e : y' • u' - y0 • u0 = (y' - y0) • u' + y0 • (u' - u0) := by
    rw [sub_smul, smul_sub]; abel
  rw [e]
  refine (oNorm_add_le _ _).trans ?_
  rw [oNorm_smul, oNorm_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left hu' (abs_nonneg _)) (mul_le_mul_of_nonneg_left hdu (abs_nonneg _))

/-- `|Y'ν' - Y/(1 - λ)| ≤ 1.01 (e_Y + Ȳ 2^{-p-4})`. -/
theorem ynu (Y' Y ν l eY Yb t : ℝ) (hY : |Y' - Y| ≤ eY) (hYb : |Y| ≤ Yb) (hν : |ν * (1 - l) - 1| ≤ t / 16)
    (hl : 0 < 1 - l) (h1 : (1 + t / 16) / (1 - l) ≤ 101 / 100) (h2 : 1 / (1 - l) ≤ 101 / 100) (ht : 0 ≤ t) :
    |Y' * ν - Y / (1 - l)| ≤ 101 / 100 * (eY + Yb * t / 16) := by
  set δ := ν * (1 - l) - 1 with hδ
  have hνe : ν = (1 + δ) / (1 - l) := by rw [hδ]; field_simp; ring
  have e : Y' * ν - Y / (1 - l) = ((Y' - Y) * (1 + δ) + Y * δ) / (1 - l) := by rw [hνe]; field_simp; ring
  rw [e, abs_div, abs_of_pos hl]
  have hδ1 : |1 + δ| ≤ 1 + t / 16 := by
    calc |1 + δ| ≤ |1| + |δ| := abs_add_le _ _
      _ ≤ 1 + t / 16 := by rw [abs_one]; linarith
  have heY : 0 ≤ eY := (abs_nonneg _).trans hY
  have hYb0 : 0 ≤ Yb := (abs_nonneg _).trans hYb
  have hn : |(Y' - Y) * (1 + δ) + Y * δ| ≤ eY * (1 + t / 16) + Yb * (t / 16) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul hY hδ1 (abs_nonneg _) heY) (mul_le_mul hYb hν (abs_nonneg _) hYb0)
  rw [div_le_iff₀ hl]
  have h1' : 1 + t / 16 ≤ 101 / 100 * (1 - l) := by rwa [div_le_iff₀ hl] at h1
  have h2' : 1 ≤ 101 / 100 * (1 - l) := by rwa [div_le_iff₀ hl] at h2
  have : eY * (1 + t / 16) + Yb * (t / 16) ≤ 101 / 100 * (eY + Yb * t / 16) * (1 - l) := by
    have a1 : eY * (1 + t / 16) ≤ eY * (101 / 100 * (1 - l)) := mul_le_mul_of_nonneg_left h1' heY
    have a2 : Yb * (t / 16) ≤ Yb * (t / 16) * (101 / 100 * (1 - l)) := by
      have : 0 ≤ Yb * (t / 16) := by positivity
      nlinarith
    nlinarith
  linarith

/-! ## The error lemmas -/

/-- E3 (i): `|κ_c' Y' - κ_c Y| ≤ κ_c (1 + 2^{-p-4}) e_Y + κ_c 2^{-p-4} Ȳ`. -/
theorem dc_real (k' k Y' Y eY Yb t : ℝ) (hk : 0 < k) (hkr : |k' / k - 1| ≤ t / 16) (hY : |Y' - Y| ≤ eY)
    (hYb : |Y| ≤ Yb) : |k' * Y' - k * Y| ≤ k * (1 + t / 16) * eY + k * (t / 16) * Yb := by
  have e1 : k' - k = k * (k' / k - 1) := by field_simp
  have hkk : |k' - k| ≤ k * (t / 16) := by rw [e1, abs_mul, abs_of_pos hk]; exact mul_le_mul_of_nonneg_left hkr hk.le
  have hk' : |k'| ≤ k * (1 + t / 16) := by
    have : |k'| ≤ |k| + |k' - k| := by
      have := abs_add_le k (k' - k); rwa [add_sub_cancel] at this
    rw [abs_of_pos hk] at this; linarith
  have e : k' * Y' - k * Y = k' * (Y' - Y) + (k' - k) * Y := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have heY : 0 ≤ eY := (abs_nonneg _).trans hY
  have ht : 0 ≤ k * (t / 16) := (abs_nonneg _).trans hkk
  exact add_le_add (mul_le_mul hk' hY (abs_nonneg _) (by linarith [abs_nonneg k']))
    (mul_le_mul hkk hYb (abs_nonneg _) ht)

/-- E16: `|q' - q°| ≤ Δ_c (1 + Ξ₁²) + c̄ |ξ'ᵀξ' - ξᵀξ|`. -/
theorem q_diff (c c' Δ cb X1 xx xx' : ℝ) (hc : |c| ≤ cb) (hcc : |c' - c| ≤ Δ) (hxx' : 0 ≤ xx')
    (hxx1' : xx' ≤ X1 ^ 2) :
    |(1 - c' + c' * xx') - (1 - c + c * xx)| ≤ Δ * (1 + X1 ^ 2) + cb * |xx' - xx| := by
  have e : (1 - c' + c' * xx') - (1 - c + c * xx) = -(c' - c) + (c' - c) * xx' + c * (xx' - xx) := by ring
  rw [e]
  have hΔ : 0 ≤ Δ := (abs_nonneg _).trans hcc
  have t1 := abs_add_le (-(c' - c) + (c' - c) * xx') (c * (xx' - xx))
  have t2 := abs_add_le (-(c' - c)) ((c' - c) * xx')
  rw [abs_neg, abs_mul, abs_of_nonneg hxx'] at t2
  rw [abs_mul] at t1
  have h1 : |c' - c| * xx' ≤ Δ * X1 ^ 2 := mul_le_mul hcc hxx1' hxx' hΔ
  have h2 : |c| * |xx' - xx| ≤ cb * |xx' - xx| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  nlinarith

/-! ## E7, E8: `u`, `w` and `P` -/

/-- `|(I + H) M x' - M x| ≤ Λ^{1/2}(ℏ Ξ₁ + e_ξ)`. -/
theorem fac_vec_err (M H : Matrix (Fin d) (Fin d) ℝ) (x x' : Fin d → ℝ) (sL X1 ex hb : ℝ) (hM : opN M ≤ sL)
    (hH : opN H ≤ hb) (hx' : oNorm x' ≤ X1) (hdx : oNorm (x' - x) ≤ ex) :
    oNorm (((1 + H) * M) *ᵥ x' - M *ᵥ x) ≤ sL * (hb * X1 + ex) := by
  have e : ((1 + H) * M) *ᵥ x' - M *ᵥ x = H *ᵥ (M *ᵥ x') + M *ᵥ (x' - x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub]; abel
  rw [e]
  have h0 := opN_nonneg M
  have hb0 : 0 ≤ hb := (opN_nonneg H).trans hH
  have h1 : oNorm (H *ᵥ (M *ᵥ x')) ≤ hb * (sL * X1) :=
    (oNorm_mulVec_le _ _).trans (mul_le_mul hH ((oNorm_mulVec_le _ _).trans
      (mul_le_mul hM hx' (oNorm_nonneg _) (h0.trans hM))) (oNorm_nonneg _) hb0)
  have h2 : oNorm (M *ᵥ (x' - x)) ≤ sL * ex :=
    (oNorm_mulVec_le _ _).trans (mul_le_mul hM hdx (oNorm_nonneg _) (h0.trans hM))
  have := oNorm_add_le (H *ᵥ (M *ᵥ x')) (M *ᵥ (x' - x))
  nlinarith

/-- `(I + H) P (I + H)ᵀ - P` in norm: at most `(2h + h²)|P|`. -/
theorem PP_err (P H : Matrix (Fin d) (Fin d) ℝ) (h L : ℝ) (hH : opN H ≤ h) (hP : opN P ≤ L) :
    opN ((1 + H) * P * (1 + H)ᵀ - P) ≤ (2 * h + h ^ 2) * L ∧ opN ((1 + H) * P * (1 + H)ᵀ) ≤ (1 + h) ^ 2 * L := by
  have hh0 : 0 ≤ h := (opN_nonneg H).trans hH
  have hL0 : 0 ≤ L := (opN_nonneg P).trans hP
  have hHt : opN Hᵀ ≤ h := by rw [opN_transpose]; exact hH
  have e : (1 + H) * P * (1 + H)ᵀ - P = H * P + P * Hᵀ + H * P * Hᵀ := by
    rw [Matrix.transpose_add, Matrix.transpose_one]; noncomm_ring
  have m1 : opN (H * P) ≤ h * L := (opN_mul_le _ _).trans (mul_le_mul hH hP (opN_nonneg _) hh0)
  have m2 : opN (P * Hᵀ) ≤ L * h := (opN_mul_le _ _).trans (mul_le_mul hP hHt (opN_nonneg _) hL0)
  have m3 : opN (H * P * Hᵀ) ≤ h * L * h :=
    (opN_mul_le _ _).trans (mul_le_mul m1 hHt (opN_nonneg _) (by positivity))
  have s1 : opN ((1 + H) * P * (1 + H)ᵀ - P) ≤ (2 * h + h ^ 2) * L := by
    rw [e]
    have := opN_add_le (H * P + P * Hᵀ) (H * P * Hᵀ)
    have := opN_add_le (H * P) (P * Hᵀ)
    nlinarith
  refine ⟨s1, ?_⟩
  have := opN_add_le ((1 + H) * P * (1 + H)ᵀ - P) P
  rw [sub_add_cancel] at this
  nlinarith

end AdversarialBco.Bit.BLP.RC
