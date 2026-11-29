/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib

@[expose] public section

/-!
# The arithmetic of the levels of LQ and DQ

Inequalities between explicit real expressions in `δ = de`, `x = log(1/δ)`, `λ = lam = 1/(725 d (36x)²)`, `ε = eps`,
`R = 134 d (log(2d + 2))^{1/2}`, `k0 = (1 - λ)⁻²`, under `14 + 3 log(d n) ≤ x`, `1/√n ≤ ε ≤ 1/2`, `n δ/λ² ≤ 1`.
The proofs rest on the common facts `arF` and `arQ`.
-/

-- The leaves share one list of hypotheses, so most of them leave some unused.
set_option linter.unusedVariables false

namespace AdversarialBco.Poly.EvSI

/-- The small quantities of the arithmetic leaves. -/
theorem arF (d n : ℕ) (de x lam eps R k0 : ℝ) (hd : 1 ≤ d) (hn : 1 ≤ n) (hde0 : 0 < de)
    (hx14 : 14 + 3 * Real.log ((d : ℝ) * n) ≤ x) (hlam : lam = 1 / (725 * d * (36 * x) ^ 2)) (heps0 : 0 < eps)
    (hepsn : 1 / Real.sqrt n ≤ eps) (hR : R = 134 * d * Real.sqrt (Real.log (2 * d + 2)))
    (hk0 : k0 = ((1 - lam) ^ 2)⁻¹) (hcnu : n * de / lam ^ 2 ≤ 1) :
    14 ≤ x ∧ 0 < lam ∧ lam ≤ 1 / 1000 ∧ 144 * x * lam ≤ 1 ∧ (d : ℝ) * lam ≤ 1 / 1000 ∧ 0 ≤ R * lam ∧
      R * lam ≤ 1 / 10000 ∧ 1 / eps ≤ n ∧ n * de ≤ lam ^ 2 ∧ de ≤ lam ^ 2 ∧ 1 ≤ k0 ∧ k0 ≤ 21 / 20 := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdn : (1 : ℝ) ≤ d * n := by nlinarith
  have hlog : 0 ≤ Real.log ((d : ℝ) * n) := Real.log_nonneg hdn
  have hx1 : 14 ≤ x := by linarith
  have hl0 : 0 < lam := by rw [hlam]; positivity
  have hdl : (d : ℝ) * lam * (725 * 1296 * x ^ 2) = 1 := by rw [hlam]; field_simp; ring
  have hdl0 : 0 ≤ (d : ℝ) * lam := by positivity
  have hdlx : (d : ℝ) * lam * x ≤ 1 / (725 * 1296 * 14) := by
    rw [le_div_iff₀ (by norm_num)]
    have : (d : ℝ) * lam * x * (725 * 1296 * 14) ≤ (d : ℝ) * lam * x * (725 * 1296 * x) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    nlinarith
  have hdls : (d : ℝ) * lam ≤ 1 / 1000 := by
    have : (d : ℝ) * lam * 14 ≤ (d : ℝ) * lam * x := mul_le_mul_of_nonneg_left hx1 hdl0
    have h2 : (1 : ℝ) / (725 * 1296 * 14) ≤ 14 / 1000 := by norm_num
    linarith
  have hld : lam ≤ (d : ℝ) * lam := by nlinarith
  have hls : lam ≤ 1 / 1000 := by linarith
  have hlx : 144 * x * lam ≤ 1 := by
    have : x * lam ≤ (d : ℝ) * lam * x := by nlinarith
    have h2 : (1 : ℝ) / (725 * 1296 * 14) ≤ 1 / 144 := by norm_num
    linarith
  have hL2 : Real.log (2 * d + 2) ≤ x := by
    have h4 : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc Real.log (2 * d + 2) ≤ Real.log (4 * (d * n)) := Real.log_le_log (by positivity) (by nlinarith)
      _ = Real.log 4 + Real.log (d * n) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ x := by linarith
  have hsL : Real.sqrt (Real.log (2 * d + 2)) ≤ x := by
    calc _ ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = x := Real.sqrt_sq (by linarith)
  have hRl0 : 0 ≤ R * lam := by rw [hR]; positivity
  have hRl : R * lam ≤ 1 / 10000 := by
    have e : R * lam = 134 * Real.sqrt (Real.log (2 * d + 2)) * ((d : ℝ) * lam) := by rw [hR]; ring
    rw [e]
    calc _ ≤ 134 * x * ((d : ℝ) * lam) := by gcongr
      _ = 134 * ((d : ℝ) * lam * x) := by ring
      _ ≤ 134 * (1 / (725 * 1296 * 14)) := by gcongr
      _ ≤ 1 / 10000 := by norm_num
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have he1 : 1 ≤ eps * Real.sqrt n := by rwa [div_le_iff₀ hsn] at hepsn
  have hsnn : Real.sqrt n ≤ n := by
    calc Real.sqrt n ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = n := Real.sqrt_sq (by linarith)
  have he : 1 / eps ≤ n := by
    rw [div_le_iff₀ heps0]
    have := mul_le_mul_of_nonneg_left hsnn heps0.le; linarith
  have hnd : n * de ≤ lam ^ 2 := by rwa [div_le_one (by positivity)] at hcnu
  have hde2 : de ≤ lam ^ 2 := by
    have := mul_le_mul_of_nonneg_right hnR hde0.le; linarith
  have hk1 : 1 ≤ k0 := by
    rw [hk0]; exact one_le_inv_iff₀.2 ⟨pow_pos (by linarith) 2, pow_le_one₀ (by linarith) (by linarith)⟩
  have hk2 : k0 ≤ 21 / 20 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 999 / 1000) (by linarith : (999 / 1000 : ℝ) ≤ 1 - lam) 2
    rw [hk0, inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num at h ⊢; linarith
  exact ⟨hx1, hl0, hls, hlx, hdls, hRl0, hRl, he, hnd, hde2, hk1, hk2⟩

/-- `λ Q ≤ (1 + 10⁻³)/(72 x λ)`. -/
theorem arQ (de x lam : ℝ) (hde0 : 0 < de) (hx1 : 14 ≤ x) (hl0 : 0 < lam) (hls : lam ≤ 1 / 1000)
    (hlx : 144 * x * lam ≤ 1) (hde2 : de ≤ lam ^ 2) :
    lam * ((1 + de) / (2 * (36 * x) * lam ^ 2) + 2 * de ^ 6) ≤ 1001 / 1000 / (72 * x * lam) := by
  have hx0 : 0 < x := by linarith
  have e1 : lam * ((1 + de) / (2 * (36 * x) * lam ^ 2) + 2 * de ^ 6) =
      ((1 + de) + 2 * de ^ 6 * lam * (72 * x * lam)) / (72 * x * lam) := by field_simp; ring
  rw [e1]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hde1 : de ≤ 1 / 1000000 := by nlinarith
  have hd6 : de ^ 6 ≤ de := pow_le_of_le_one hde0.le (by linarith) (by norm_num)
  have h3 : 2 * de ^ 6 * lam * (72 * x * lam) = de ^ 6 * lam * (144 * x * lam) := by ring
  have h4 : de ^ 6 * lam * (144 * x * lam) ≤ (1 / 1000000) * (1 / 1000) * 1 :=
    mul_le_mul (mul_le_mul (hd6.trans hde1) hls hl0.le (by norm_num)) hlx (by positivity) (by positivity)
  linarith


open scoped ENNReal NNReal Matrix RealInnerProductSpace
open AdversarialBco AdversarialBco.Poly AdversarialBco.Poly.EvSI

-- helper lemma for the main inequality
theorem lqC_exp_ineq (x R : ℝ) (hR : R ≤ Real.exp (x / 2) / 4) (hx : 14 ≤ x) :
    1 + 2 * R * (Real.exp x) ^ 4 ≤ (Real.exp x) ^ 5 := by
  have hx_half_ge_7 : 7 ≤ x / 2 := by linarith
  have h_exp_half_ge_128 : 128 ≤ Real.exp (x / 2) := by
    have h_exp_7_ge_128 : 128 ≤ Real.exp 7 := by
      calc
        128 = (2 : ℝ)^7 := by norm_num
        _ ≤ (Real.exp 1)^7 := by
          have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
          have h2_nonneg : 0 ≤ (2 : ℝ) := by norm_num
          exact pow_le_pow_left₀ h2_nonneg h2le 7
        _ = Real.exp 7 := by
          simp
    have h_exp_mono : Real.exp 7 ≤ Real.exp (x / 2) :=
      Real.exp_le_exp_of_le hx_half_ge_7
    linarith
  have hR_bound : 2 * R * (Real.exp x) ^ 4 ≤ Real.exp (9 * x / 2) / 2 := by
    have htemp : 2 * R ≤ 2 * (Real.exp (x / 2) / 4) := by linarith
    calc
      2 * R * (Real.exp x) ^ 4 ≤ (2 * (Real.exp (x / 2) / 4)) * (Real.exp x) ^ 4 :=
        mul_le_mul_of_nonneg_right htemp (by positivity)
      _ = (Real.exp (x / 2) * (Real.exp x) ^ 4) / 2 := by ring
      _ = (Real.exp (x / 2) * Real.exp (4 * x)) / 2 := by
        rw [show (Real.exp x)^4 = Real.exp (4*x) from by simpa using (Real.exp_nat_mul x 4).symm]
      _ = Real.exp (x / 2 + 4 * x) / 2 := by rw [Real.exp_add]
      _ = Real.exp (9 * x / 2) / 2 := by ring
  have h_main_ineq : 1 + Real.exp (9 * x / 2) / 2 ≤ (Real.exp x) ^ 5 := by
    have h_nonneg_exp : 0 ≤ Real.exp (9 * x / 2) := by positivity
    have h_mul : Real.exp (9 * x / 2) * 128 ≤ Real.exp (9 * x / 2) * Real.exp (x / 2) :=
      mul_le_mul_of_nonneg_left h_exp_half_ge_128 h_nonneg_exp
    have h_sum : Real.exp (9 * x / 2) / 2 + 1 ≤ Real.exp (9 * x / 2) * 128 := by
      have hpos : 1 ≤ Real.exp (9 * x / 2) := by
        have h_nonneg : 0 ≤ 9 * x / 2 := by nlinarith
        exact Real.one_le_exp_iff.mpr h_nonneg
      calc
        Real.exp (9 * x / 2) / 2 + 1 ≤ Real.exp (9 * x / 2) / 2 + Real.exp (9 * x / 2) := by linarith
        _ = Real.exp (9 * x / 2) * (3/2) := by ring
        _ ≤ Real.exp (9 * x / 2) * 128 :=
          mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    calc
      1 + Real.exp (9 * x / 2) / 2 = Real.exp (9 * x / 2) / 2 + 1 := by ring
      _ ≤ Real.exp (9 * x / 2) * 128 := h_sum
      _ ≤ Real.exp (9 * x / 2) * Real.exp (x / 2) := h_mul
      _ = Real.exp (9 * x / 2 + x / 2) := by rw [Real.exp_add]
      _ = Real.exp (5 * x) := by ring
      _ = (Real.exp x) ^ 5 := by simpa using (Real.exp_nat_mul x 5)
  linarith

theorem lq_card (d n : ℕ) (de x lam eps R k0 : ℝ) (hd : 1 ≤ d) (hn : 1 ≤ n) (hde0 : 0 < de) (hde1 : de < 1)
    (hx : x = Real.log (1 / de)) (hx14 : 14 + 3 * Real.log ((d : ℝ) * n) ≤ x)
    (hlam : lam = 1 / (725 * d * (36 * x) ^ 2)) (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 2)
    (hepsn : 1 / Real.sqrt n ≤ eps) (hR : R = 134 * d * Real.sqrt (Real.log (2 * d + 2)))
    (hk0 : k0 = ((1 - lam) ^ 2)⁻¹) (hcnu : n * de / lam ^ 2 ≤ 1) (C : ℝ) (hC1 : 1 ≤ C) (hC : C ≤ (1 + 2 * R / de ^ 4) ^ d) :
    Real.log C ≤ 5 * d * x := by
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hdn_ge_one : (1 : ℝ) ≤ (d : ℝ) * (n : ℝ) := by
    nlinarith
  have hx_ge_14 : 14 ≤ x := by
    have hlog_nonneg : 0 ≤ Real.log ((d : ℝ) * n) := Real.log_nonneg hdn_ge_one
    linarith
  have h_exp_x : Real.exp x = 1 / de := by
    rw [hx, Real.exp_log (div_pos (by norm_num) hde0)]
  have hde_eq : de = Real.exp (-x) := by
    calc
      de = (1 / de)⁻¹ := by field_simp
      _ = (Real.exp x)⁻¹ := by rw [h_exp_x]
      _ = Real.exp (-x) := by rw [Real.exp_neg]
  have h_log_dn_le : Real.log ((d : ℝ) * n) ≤ (x - 14) / 3 := by linarith
  have h_log_d_le : Real.log (d : ℝ) ≤ (x - 14) / 3 := by
    have h_log_mul : Real.log ((d : ℝ) * (n : ℝ)) = Real.log (d : ℝ) + Real.log (n : ℝ) :=
      Real.log_mul (by linarith) (by linarith)
    have h_log_n_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn'
    rw [h_log_mul] at h_log_dn_le
    linarith
  have hd_le_exp : (d : ℝ) ≤ Real.exp ((x - 14) / 3) := by
    rw [← Real.log_le_iff_le_exp (by exact_mod_cast hd_pos)]
    exact h_log_d_le
  have h_log_2d2_le_3d : Real.log (2 * (d : ℝ) + 2) ≤ 3 * (d : ℝ) := by
    have hpos : 0 < 2 * (d : ℝ) + 2 := by nlinarith
    have h := Real.log_le_sub_one_of_pos hpos
    nlinarith
  have h_sqrt_d_le : Real.sqrt (d : ℝ) ≤ Real.exp ((x - 14) / 6) := by
    have h_exp_nonneg : 0 ≤ Real.exp ((x - 14) / 6) := by positivity
    have hd_sq : (d : ℝ) ≤ (Real.exp ((x - 14) / 6)) ^ 2 := by
      calc
        (d : ℝ) ≤ Real.exp ((x - 14) / 3) := hd_le_exp
        _ = Real.exp (((x - 14) / 6) + ((x - 14) / 6)) := by ring
        _ = Real.exp ((x - 14) / 6) * Real.exp ((x - 14) / 6) := by rw [Real.exp_add]
        _ = (Real.exp ((x - 14) / 6)) ^ 2 := by ring
    calc
      Real.sqrt (d : ℝ) ≤ Real.sqrt ((Real.exp ((x - 14) / 6)) ^ 2) :=
        Real.sqrt_le_sqrt hd_sq
      _ = Real.exp ((x - 14) / 6) := Real.sqrt_sq h_exp_nonneg
  have hR_le : R ≤ 134 * Real.sqrt 3 * Real.exp ((x - 14) / 2) := by
    rw [hR]
    have h_sqrt_log_le : Real.sqrt (Real.log (2 * (d : ℝ) + 2)) ≤ Real.sqrt (3 * (d : ℝ)) :=
      Real.sqrt_le_sqrt h_log_2d2_le_3d
    have h_sqrt_3d : Real.sqrt (3 * (d : ℝ)) = Real.sqrt 3 * Real.sqrt (d : ℝ) := by
      rw [Real.sqrt_mul (by norm_num : 0 ≤ (3 : ℝ))]
    calc
      134 * (d : ℝ) * Real.sqrt (Real.log (2 * (d : ℝ) + 2))
          ≤ 134 * (d : ℝ) * Real.sqrt (3 * (d : ℝ)) := by nlinarith
      _ = 134 * (d : ℝ) * (Real.sqrt 3 * Real.sqrt (d : ℝ)) := by rw [h_sqrt_3d]
      _ = 134 * Real.sqrt 3 * ((d : ℝ) * Real.sqrt (d : ℝ)) := by ring
      _ ≤ 134 * Real.sqrt 3 * (Real.exp ((x - 14) / 3) * Real.exp ((x - 14) / 6)) := by
        have h_mul : (d : ℝ) * Real.sqrt (d : ℝ) ≤
            Real.exp ((x - 14) / 3) * Real.exp ((x - 14) / 6) := by
          have h_nonneg_sqrt_d : 0 ≤ Real.sqrt (d : ℝ) := by positivity
          have h_nonneg_exp1 : 0 ≤ Real.exp ((x - 14) / 3) := by positivity
          exact mul_le_mul hd_le_exp h_sqrt_d_le h_nonneg_sqrt_d h_nonneg_exp1
        have h_nonneg_sqrt3 : 0 ≤ Real.sqrt 3 := by positivity
        have h_nonneg_d : 0 ≤ (d : ℝ) := by linarith
        nlinarith
      _ = 134 * Real.sqrt 3 * Real.exp ((x - 14) / 2) := by
        rw [← Real.exp_add]
        ring
  have h_numeric : 536 * Real.sqrt 3 ≤ Real.exp 7 := by
    have h_sq_eq : (536 * Real.sqrt 3)^2 = 861888 := by
      calc
        (536 * Real.sqrt 3)^2 = 536^2 * (Real.sqrt 3)^2 := by ring
        _ = 287296 * (Real.sqrt 3)^2 := by norm_num
        _ = 287296 * 3 := by rw [Real.sq_sqrt (show 0 ≤ (3 : ℝ) from by norm_num)]
        _ = 861888 := by norm_num
    have h_lt_sq : 861888 < (Real.exp 7)^2 := by
      have h_exp_one_gt : (27 : ℝ) / 10 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h_pow_gt : ((27 : ℝ) / 10)^14 < (Real.exp 1)^14 :=
        pow_lt_pow_left₀ h_exp_one_gt (by norm_num) (by norm_num : 14 ≠ 0)
      have h_exp_14_eq : (Real.exp 1)^14 = Real.exp 14 := by
        rw [Real.exp_one_pow 14]
        norm_num
      have h_exp_14_eq' : Real.exp 14 = (Real.exp 7)^2 := by
        calc
          Real.exp 14 = Real.exp ((7 : ℝ) + 7) := by norm_num
          _ = Real.exp 7 * Real.exp 7 := by rw [Real.exp_add]
          _ = (Real.exp 7)^2 := by ring
      have h_num : 861888 < ((27 : ℝ) / 10)^14 := by norm_num
      calc
        861888 < ((27 : ℝ) / 10)^14 := h_num
        _ < (Real.exp 1)^14 := h_pow_gt
        _ = Real.exp 14 := h_exp_14_eq
        _ = (Real.exp 7)^2 := h_exp_14_eq'
    have h_sq_lt : (536 * Real.sqrt 3)^2 < (Real.exp 7)^2 := by linarith
    have h_nonneg : 0 ≤ 536 * Real.sqrt 3 := by positivity
    have h_exp_nonneg : 0 ≤ Real.exp 7 := by positivity
    exact ((pow_lt_pow_iff_left₀ h_nonneg h_exp_nonneg (by norm_num : 2 ≠ 0)).mp h_sq_lt).le
  have h_bound_R : 134 * Real.sqrt 3 * Real.exp ((x - 14) / 2) ≤ Real.exp (x / 2) / 4 := by
    have h_exp_identity : Real.exp (x / 2) = Real.exp ((x - 14) / 2) * Real.exp 7 := by
      calc
        Real.exp (x / 2) = Real.exp (((x - 14) / 2) + 7) := by ring
        _ = Real.exp ((x - 14) / 2) * Real.exp 7 := by rw [Real.exp_add]
    rw [h_exp_identity]
    have hpos : 0 ≤ Real.exp ((x - 14) / 2) := by positivity
    have hineq : 134 * Real.sqrt 3 ≤ Real.exp 7 / 4 := by linarith [h_numeric]
    calc
      134 * Real.sqrt 3 * Real.exp ((x - 14) / 2) ≤
          (Real.exp 7 / 4) * Real.exp ((x - 14) / 2) :=
        mul_le_mul_of_nonneg_right hineq hpos
      _ = (Real.exp ((x - 14) / 2) * Real.exp 7) / 4 := by ring
  have hR_le_exp : R ≤ Real.exp (x / 2) / 4 := by
    linarith
  have h_main : 1 + 2 * R / de ^ 4 ≤ (de ^ 5)⁻¹ := by
    rw [hde_eq]
    -- de = exp(-x), so 1/de^4 = (exp x)^4 and (de^5)⁻¹ = (exp x)^5
    have h1 : 2 * R / (Real.exp (-x)) ^ 4 = 2 * R * (Real.exp x) ^ 4 := by
      calc
        2 * R / (Real.exp (-x)) ^ 4 = 2 * R / ((Real.exp x)⁻¹) ^ 4 := by rw [Real.exp_neg]
        _ = 2 * R / ((Real.exp x) ^ 4)⁻¹ := by simp
        _ = 2 * R * ((Real.exp x) ^ 4) := by field_simp
        _ = 2 * R * (Real.exp x) ^ 4 := rfl
    have h2 : ((Real.exp (-x)) ^ 5)⁻¹ = (Real.exp x) ^ 5 := by
      calc
        ((Real.exp (-x)) ^ 5)⁻¹ = (((Real.exp x)⁻¹) ^ 5)⁻¹ := by rw [Real.exp_neg]
        _ = ((Real.exp x) ^ 5)⁻¹⁻¹ := by simp
        _ = (Real.exp x) ^ 5 := by simp
    rw [h1, h2]
    exact lqC_exp_ineq x R hR_le_exp hx_ge_14
  have hC_bound : C ≤ ((de ^ 5)⁻¹) ^ d := by
    apply le_trans hC
    have h_base : 1 + 2 * R / de ^ 4 ≤ (de ^ 5)⁻¹ := h_main
    have h_nonneg_base : 0 ≤ 1 + 2 * R / de ^ 4 := by
      have hR_nonneg : 0 ≤ R := by
        rw [hR]
        positivity
      positivity
    exact pow_le_pow_left₀ h_nonneg_base h_base d
  have h_log_C : Real.log C ≤ Real.log (((de ^ 5)⁻¹) ^ d) :=
    Real.log_le_log (by linarith [hC1]) hC_bound
  have h_log_pow : Real.log (((de ^ 5)⁻¹) ^ d) = (d : ℝ) * Real.log ((de ^ 5)⁻¹) := by
    rw [Real.log_pow]
  have h_log_inv : Real.log ((de ^ 5)⁻¹) = -Real.log (de ^ 5) := by
    rw [Real.log_inv]
  have h_log_de5 : Real.log (de ^ 5) = 5 * Real.log de := by
    rw [Real.log_pow, Nat.cast_ofNat]
  have h_log_de : Real.log de = -x := by
    rw [hde_eq, Real.log_exp]
  calc
    Real.log C ≤ Real.log (((de ^ 5)⁻¹) ^ d) := h_log_C
    _ = d * Real.log ((de ^ 5)⁻¹) := h_log_pow
    _ = d * (-Real.log (de ^ 5)) := by rw [h_log_inv]
    _ = d * (-(5 * Real.log de)) := by rw [h_log_de5]
    _ = d * (-(5 * (-x))) := by rw [h_log_de]
    _ = 5 * d * x := by ring

/-- `W δ² ≤ 10⁻⁴`, the core of the two tails. -/
theorem tailC_core (d n : ℕ) (de x lam eps R : ℝ) (hd : 1 ≤ d) (hn : 1 ≤ n) (hde0 : 0 < de)
    (hx14 : 14 + 3 * Real.log ((d : ℝ) * n) ≤ x) (hlam : lam = 1 / (725 * d * (36 * x) ^ 2)) (heps0 : 0 < eps)
    (hepsn : 1 / Real.sqrt n ≤ eps) (hR : R = 134 * d * Real.sqrt (Real.log (2 * d + 2)))
    (hcnu : n * de / lam ^ 2 ≤ 1) :
    (72 + 25600 * (R ^ 4 + 3 * (d : ℝ) ^ 2) / eps ^ 4) * de ^ 2 ≤ 1 / 10000 := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdn : (1 : ℝ) ≤ d * n := by nlinarith
  have hlog : 0 ≤ Real.log ((d : ℝ) * n) := Real.log_nonneg hdn
  have hx1 : 14 ≤ x := by linarith
  have hl0 : 0 < lam := by rw [hlam]; positivity
  -- `d λ (725 · 1296 x²) = 1`
  have hdl : (d : ℝ) * lam * (725 * 1296 * x ^ 2) = 1 := by rw [hlam]; field_simp; ring
  have hdl0 : 0 ≤ (d : ℝ) * lam := by positivity
  have hdlx : (d : ℝ) * lam * x ≤ 1 / (725 * 1296 * 14) := by
    rw [le_div_iff₀ (by norm_num)]
    have : (d : ℝ) * lam * x * (725 * 1296 * 14) ≤ (d : ℝ) * lam * x * (725 * 1296 * x) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    nlinarith
  have hdls : (d : ℝ) * lam ≤ 1 / 1000 := by
    have : (d : ℝ) * lam * 14 ≤ (d : ℝ) * lam * x := mul_le_mul_of_nonneg_left hx1 hdl0
    have h2 : (1 : ℝ) / (725 * 1296 * 14) ≤ 14 / 1000 := by norm_num
    linarith
  have hls : lam ≤ 1 / 1000 := by
    have : lam ≤ (d : ℝ) * lam := by nlinarith
    linarith
  -- `log(2d + 2) ≤ x`, so `R λ ≤ 134 x d λ`
  have hL2 : Real.log (2 * d + 2) ≤ x := by
    have h4 : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc Real.log (2 * d + 2) ≤ Real.log (4 * (d * n)) := Real.log_le_log (by positivity) (by nlinarith)
      _ = Real.log 4 + Real.log (d * n) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ x := by linarith
  have hsL : Real.sqrt (Real.log (2 * d + 2)) ≤ x := by
    calc _ ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = x := Real.sqrt_sq (by linarith)
  have hRl0 : 0 ≤ R * lam := by rw [hR]; positivity
  have hRl : R * lam ≤ 1 / 10000 := by
    have e : R * lam = 134 * Real.sqrt (Real.log (2 * d + 2)) * ((d : ℝ) * lam) := by rw [hR]; ring
    rw [e]
    calc _ ≤ 134 * x * ((d : ℝ) * lam) := by gcongr
      _ = 134 * ((d : ℝ) * lam * x) := by ring
      _ ≤ 134 * (1 / (725 * 1296 * 14)) := by gcongr
      _ ≤ 1 / 10000 := by norm_num
  -- `1/ε⁴ ≤ n²` and `n δ ≤ λ²`
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have he1 : 1 ≤ eps * Real.sqrt n := by rwa [div_le_iff₀ hsn] at hepsn
  have he4 : 1 / eps ^ 4 ≤ (n : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ (eps * Real.sqrt n) ^ 4 := one_le_pow₀ he1
    have h2 : (eps * Real.sqrt n) ^ 4 = eps ^ 4 * (n : ℝ) ^ 2 := by
      rw [mul_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul (Real.sqrt _), Real.sq_sqrt (by linarith)]
    nlinarith
  have hnd : n * de ≤ lam ^ 2 := by rwa [div_le_one (by positivity)] at hcnu
  have hde2 : de ≤ lam ^ 2 := by nlinarith
  have hnd2 : (n : ℝ) ^ 2 * de ^ 2 ≤ lam ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) hnd 2
    rw [mul_pow] at this; nlinarith
  have hde4 : de ^ 2 ≤ lam ^ 4 := by
    have := pow_le_pow_left₀ hde0.le hde2 2
    rw [← pow_mul] at this; exact this
  have hW : (72 + 25600 * (R ^ 4 + 3 * (d : ℝ) ^ 2) / eps ^ 4) * de ^ 2 ≤
      72 * lam ^ 4 + 25600 * ((R * lam) ^ 4 + 3 * ((d : ℝ) * lam) ^ 2 * lam ^ 2) := by
    have hA : 0 ≤ R ^ 4 + 3 * (d : ℝ) ^ 2 := by positivity
    have h1 : (R ^ 4 + 3 * (d : ℝ) ^ 2) / eps ^ 4 * de ^ 2 ≤ (R ^ 4 + 3 * (d : ℝ) ^ 2) * lam ^ 4 := by
      rw [div_eq_mul_one_div, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hA
      calc 1 / eps ^ 4 * de ^ 2 ≤ (n : ℝ) ^ 2 * de ^ 2 := mul_le_mul_of_nonneg_right he4 (by positivity)
        _ ≤ lam ^ 4 := hnd2
    have e : (R ^ 4 + 3 * (d : ℝ) ^ 2) * lam ^ 4 = (R * lam) ^ 4 + 3 * ((d : ℝ) * lam) ^ 2 * lam ^ 2 := by ring
    calc _ = 72 * de ^ 2 + 25600 * ((R ^ 4 + 3 * (d : ℝ) ^ 2) / eps ^ 4 * de ^ 2) := by ring
      _ ≤ 72 * lam ^ 4 + 25600 * ((R ^ 4 + 3 * (d : ℝ) ^ 2) * lam ^ 4) := by gcongr
      _ = _ := by rw [e]
  have a1 : lam ^ 4 ≤ (1 / 1000) ^ 4 := pow_le_pow_left₀ hl0.le hls 4
  have a2 : (R * lam) ^ 4 ≤ (1 / 10000) ^ 4 := pow_le_pow_left₀ hRl0 hRl 4
  have a3 : ((d : ℝ) * lam) ^ 2 ≤ (1 / 1000) ^ 2 := pow_le_pow_left₀ hdl0 hdls 2
  have a4 : lam ^ 2 ≤ (1 / 1000) ^ 2 := pow_le_pow_left₀ hl0.le hls 2
  have a5 : ((d : ℝ) * lam) ^ 2 * lam ^ 2 ≤ (1 / 1000) ^ 2 * (1 / 1000) ^ 2 :=
    mul_le_mul a3 a4 (by positivity) (by positivity)
  norm_num at a1 a2 a5
  linarith

theorem tailC_exp (de x : ℝ) (hde0 : 0 < de) (hx : x = Real.log (1 / de)) : Real.exp (-x) = de := by
  rw [Real.exp_neg, hx, Real.exp_log (by positivity), one_div, inv_inv]

theorem lq_tail (d n : ℕ) (de x lam eps R k0 : ℝ) (hd : 1 ≤ d) (hn : 1 ≤ n) (hde0 : 0 < de) (hde1 : de < 1)
    (hx : x = Real.log (1 / de)) (hx14 : 14 + 3 * Real.log ((d : ℝ) * n) ≤ x)
    (hlam : lam = 1 / (725 * d * (36 * x) ^ 2)) (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 2)
    (hepsn : 1 / Real.sqrt n ≤ eps) (hR : R = 134 * d * Real.sqrt (Real.log (2 * d + 2)))
    (hk0 : k0 = ((1 - lam) ^ 2)⁻¹) (hcnu : n * de / lam ^ 2 ≤ 1) :
    Real.sqrt (72 + 25600 * (R ^ 4 + 3 * (d : ℝ) ^ 2) / eps ^ 4) * Real.sqrt (Real.sqrt 105 * Real.exp (-(8 * x) / 4)) ≤ 1 := by
  have hc := tailC_core d n de x lam eps R hd hn hde0 hx14 hlam heps0 hepsn hR hcnu
  have he : Real.exp (-(8 * x) / 4) = de ^ 2 := by
    rw [show -(8 * x) / 4 = ((2 : ℕ) : ℝ) * (-x) by push_cast; ring, Real.exp_nat_mul, tailC_exp de x hde0 hx]
  have hW0 : 0 ≤ 72 + 25600 * (R ^ 4 + 3 * (d : ℝ) ^ 2) / eps ^ 4 := by positivity
  have h105 : Real.sqrt 105 ≤ 11 :=
    (Real.sqrt_le_sqrt (by norm_num : (105 : ℝ) ≤ 11 ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
  rw [he, ← Real.sqrt_mul hW0, ← Real.sqrt_one]
  apply Real.sqrt_le_sqrt
  have e : (72 + 25600 * (R ^ 4 + 3 * (d : ℝ) ^ 2) / eps ^ 4) * (Real.sqrt 105 * de ^ 2) =
      Real.sqrt 105 * ((72 + 25600 * (R ^ 4 + 3 * (d : ℝ) ^ 2) / eps ^ 4) * de ^ 2) := by ring
  rw [e]
  have h0 : 0 ≤ (72 + 25600 * (R ^ 4 + 3 * (d : ℝ) ^ 2) / eps ^ 4) * de ^ 2 := by positivity
  nlinarith [Real.sqrt_nonneg 105]

theorem dq_tail (d n : ℕ) (de x lam eps R k0 : ℝ) (hd : 1 ≤ d) (hn : 1 ≤ n) (hde0 : 0 < de) (hde1 : de < 1)
    (hx : x = Real.log (1 / de)) (hx14 : 14 + 3 * Real.log ((d : ℝ) * n) ≤ x)
    (hlam : lam = 1 / (725 * d * (36 * x) ^ 2)) (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 2)
    (hepsn : 1 / Real.sqrt n ≤ eps) (hR : R = 134 * d * Real.sqrt (Real.log (2 * d + 2)))
    (hk0 : k0 = ((1 - lam) ^ 2)⁻¹) (hcnu : n * de / lam ^ 2 ≤ 1) :
    Real.sqrt (72 + 25600 * (R ^ 4 + 3 * (d : ℝ) ^ 2) / eps ^ 4) * Real.sqrt (Real.sqrt 2027025 * Real.exp (-Real.sqrt ((16 * x) ^ 2) / 4)) ≤ 1 := by
  have hc := tailC_core d n de x lam eps R hd hn hde0 hx14 hlam heps0 hepsn hR hcnu
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log ((d : ℝ) * n) := Real.log_nonneg (by nlinarith)
  have hx0 : 0 ≤ x := by linarith
  have he : Real.exp (-Real.sqrt ((16 * x) ^ 2) / 4) = de ^ 4 := by
    rw [Real.sqrt_sq (by linarith), show -(16 * x) / 4 = ((4 : ℕ) : ℝ) * (-x) by push_cast; ring,
      Real.exp_nat_mul, tailC_exp de x hde0 hx]
  have hW0 : 0 ≤ 72 + 25600 * (R ^ 4 + 3 * (d : ℝ) ^ 2) / eps ^ 4 := by positivity
  have hs : Real.sqrt 2027025 ≤ 1424 :=
    (Real.sqrt_le_sqrt (by norm_num : (2027025 : ℝ) ≤ 1424 ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
  have hd2 : de ^ 2 ≤ 1 := pow_le_one₀ hde0.le hde1.le
  rw [he, ← Real.sqrt_mul hW0, ← Real.sqrt_one]
  apply Real.sqrt_le_sqrt
  have e : (72 + 25600 * (R ^ 4 + 3 * (d : ℝ) ^ 2) / eps ^ 4) * (Real.sqrt 2027025 * de ^ 4) =
      Real.sqrt 2027025 * ((72 + 25600 * (R ^ 4 + 3 * (d : ℝ) ^ 2) / eps ^ 4) * de ^ 2) * de ^ 2 := by ring
  rw [e]
  have h0 : 0 ≤ (72 + 25600 * (R ^ 4 + 3 * (d : ℝ) ^ 2) / eps ^ 4) * de ^ 2 := by positivity
  have h1 : Real.sqrt 2027025 * ((72 + 25600 * (R ^ 4 + 3 * (d : ℝ) ^ 2) / eps ^ 4) * de ^ 2) ≤ 1424 * (1 / 10000) :=
    mul_le_mul hs hc h0 (by norm_num)
  have h2 : 0 ≤ Real.sqrt 2027025 * ((72 + 25600 * (R ^ 4 + 3 * (d : ℝ) ^ 2) / eps ^ 4) * de ^ 2) := by positivity
  nlinarith

theorem lq_V (d n : ℕ) (de x lam eps R k0 : ℝ) (hd : 1 ≤ d) (hn : 1 ≤ n) (hde0 : 0 < de) (hde1 : de < 1)
    (hx : x = Real.log (1 / de)) (hx14 : 14 + 3 * Real.log ((d : ℝ) * n) ≤ x)
    (hlam : lam = 1 / (725 * d * (36 * x) ^ 2)) (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 2)
    (hepsn : 1 / Real.sqrt n ≤ eps) (hR : R = 134 * d * Real.sqrt (Real.log (2 * d + 2)))
    (hk0 : k0 = ((1 - lam) ^ 2)⁻¹) (hcnu : n * de / lam ^ 2 ≤ 1) (T : ℝ) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    k0 * (((1 + de) / (2 * (36 * x) * lam ^ 2) + 2 * de ^ 6) * (8 * x * (9 * n) + n * T)) ≤ 11 / 10 * n / lam ^ 2 := by
  obtain ⟨hx1, hl0, hls, hlx, -, -, -, -, -, hde2, hk1, hk2⟩ :=
    arF d n de x lam eps R k0 hd hn hde0 hx14 hlam heps0 hepsn hR hk0 hcnu
  have hq := arQ de x lam hde0 hx1 hl0 hls hlx hde2
  have hx0 : 0 < x := by linarith
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hQ0 : 0 ≤ (1 + de) / (2 * (36 * x) * lam ^ 2) + 2 * de ^ 6 := by positivity
  have e : k0 * (((1 + de) / (2 * (36 * x) * lam ^ 2) + 2 * de ^ 6) * (8 * x * (9 * n) + n * T)) =
      k0 * (lam * ((1 + de) / (2 * (36 * x) * lam ^ 2) + 2 * de ^ 6)) * ((72 * x * n + n * T) / lam) := by
    field_simp; ring
  rw [e]
  have h1 : (72 * x * n + n * T) / lam ≤ (72 * x * n + n) / lam :=
    div_le_div_of_nonneg_right (by nlinarith) hl0.le
  calc _ ≤ 21 / 20 * (1001 / 1000 / (72 * x * lam)) * ((72 * x * n + n) / lam) := by
        gcongr
    _ = 21 / 20 * (1001 / 1000) * ((72 * x + 1) / (72 * x)) * (n / lam ^ 2) := by field_simp
    _ ≤ 11 / 10 * (n / lam ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
    _ = 11 / 10 * n / lam ^ 2 := by ring

theorem dq_V (d n : ℕ) (de x lam eps R k0 : ℝ) (hd : 1 ≤ d) (hn : 1 ≤ n) (hde0 : 0 < de) (hde1 : de < 1)
    (hx : x = Real.log (1 / de)) (hx14 : 14 + 3 * Real.log ((d : ℝ) * n) ≤ x)
    (hlam : lam = 1 / (725 * d * (36 * x) ^ 2)) (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 2)
    (hepsn : 1 / Real.sqrt n ≤ eps) (hR : R = 134 * d * Real.sqrt (Real.log (2 * d + 2)))
    (hk0 : k0 = ((1 - lam) ^ 2)⁻¹) (hcnu : n * de / lam ^ 2 ≤ 1) (T : ℝ) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    (lam * k0) ^ 2 * (((1 + de) / (2 * (36 * x) * lam ^ 2) + 2 * de ^ 6) ^ 2 * ((16 * x) ^ 2 * (9 * n) + n * T)) ≤ n / lam ^ 2 := by
  obtain ⟨hx1, hl0, hls, hlx, -, -, -, -, -, hde2, hk1, hk2⟩ :=
    arF d n de x lam eps R k0 hd hn hde0 hx14 hlam heps0 hepsn hR hk0 hcnu
  have hq := arQ de x lam hde0 hx1 hl0 hls hlx hde2
  have hx0 : 0 < x := by linarith
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hQ0 : 0 ≤ lam * ((1 + de) / (2 * (36 * x) * lam ^ 2) + 2 * de ^ 6) := by positivity
  have e : (lam * k0) ^ 2 * (((1 + de) / (2 * (36 * x) * lam ^ 2) + 2 * de ^ 6) ^ 2 * ((16 * x) ^ 2 * (9 * n) + n * T)) =
      (k0 * (lam * ((1 + de) / (2 * (36 * x) * lam ^ 2) + 2 * de ^ 6))) ^ 2 * ((16 * x) ^ 2 * (9 * n) + n * T) := by
    ring
  rw [e]
  have h1 : k0 * (lam * ((1 + de) / (2 * (36 * x) * lam ^ 2) + 2 * de ^ 6)) ≤ 21 / 20 * (1001 / 1000 / (72 * x * lam)) :=
    mul_le_mul hk2 hq hQ0 (by norm_num)
  have h2 : (k0 * (lam * ((1 + de) / (2 * (36 * x) * lam ^ 2) + 2 * de ^ 6))) ^ 2 ≤
      (21 / 20 * (1001 / 1000 / (72 * x * lam))) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : (16 * x) ^ 2 * (9 * n) + n * T ≤ (16 * x) ^ 2 * (9 * n) + n := by nlinarith
  calc _ ≤ (21 / 20 * (1001 / 1000 / (72 * x * lam))) ^ 2 * ((16 * x) ^ 2 * (9 * n) + n) :=
        mul_le_mul h2 h3 (by positivity) (by positivity)
    _ = (21 / 20 * (1001 / 1000)) ^ 2 * ((2304 * x ^ 2 + 1) / (5184 * x ^ 2)) * (n / lam ^ 2) := by
        field_simp; ring
    _ ≤ 1 * (n / lam ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
    _ = n / lam ^ 2 := by ring

theorem lqd_R (d : ℕ) (x lam eps R : ℝ) (hd : 1 ≤ d) (hx1 : 14 ≤ x) (hl0 : 0 < lam) (heps0 : 0 < eps)
    (hR0 : 0 ≤ R) (hRl : R * lam ≤ 1 / 10000) :
    8 / eps * (2 * R) ≤ Real.sqrt d * x / (eps * lam) := by
  have hsd : 1 ≤ Real.sqrt d := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  have e : 8 / eps * (2 * R) = 16 * (R * lam) / (eps * lam) := by field_simp; ring
  rw [e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

open scoped ENNReal NNReal Matrix RealInnerProductSpace
open AdversarialBco AdversarialBco.Poly AdversarialBco.Poly.EvSI



theorem ev_log (d n : ℕ) (de x lam eps R k0 : ℝ) (hd : 1 ≤ d) (hn : 1 ≤ n) (hde0 : 0 < de) (hde1 : de < 1)
    (hx : x = Real.log (1 / de)) (hx14 : 14 + 3 * Real.log ((d : ℝ) * n) ≤ x)
    (hlam : lam = 1 / (725 * d * (36 * x) ^ 2)) (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 2)
    (hepsn : 1 / Real.sqrt n ≤ eps) (hR : R = 134 * d * Real.sqrt (Real.log (2 * d + 2)))
    (hk0 : k0 = ((1 - lam) ^ 2)⁻¹) (hcnu : n * de / lam ^ 2 ≤ 1) (C M k : ℝ) (hk1 : 1 ≤ k) (hk : k ≤ 21) (hC1 : 1 ≤ C) (hC : Real.log C ≤ 5 * d * x)
    (hM1 : 1 ≤ M) (hM : M ≤ Real.sqrt n) :
    Real.log (4 * (n * C) * M / (de / k)) ≤ 7 * d * x := by
  -- x ≥ 14 (from hx14 and log(d*n) ≥ 0)
  have hx_ge_14 : 14 ≤ x := by
    have h_nonneg : 0 ≤ Real.log ((d : ℝ) * n) :=
      Real.log_nonneg (by
        have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
        have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith)
    linarith
  -- log 4 ≤ 2 (since log 4 = 2*log 2 and log 2 ≤ 1)
  have hlog_4_bound : Real.log 4 ≤ 2 := by
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
    rw [hlog4]
    nlinarith
  -- log 21 ≤ 5 (since exp(5) > 2^5 = 32 > 21)
  have hlog_21_bound : Real.log 21 ≤ 5 := by
    have h_exp5_gt_21 : (21 : ℝ) < Real.exp 5 := by
      have h2_lt_exp1 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
      have h_exp5 : Real.exp 5 = (Real.exp 1) ^ 5 := by
        rw [← Real.exp_nat_mul 1 5]
        norm_num
      rw [h_exp5]
      have h32 : (21 : ℝ) < (2 : ℝ) ^ 5 := by norm_num
      have h2pow5_lt : (2 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
        pow_lt_pow_left₀ h2_lt_exp1 (by linarith) (by norm_num : (5 : ℕ) ≠ 0)
      linarith
    by_contra! h
    -- h : 5 < Real.log 21
    have h_exp_lt : Real.exp 5 < 21 := by
      calc
        Real.exp 5 < Real.exp (Real.log 21) := Real.exp_lt_exp.mpr h
        _ = 21 := Real.exp_log (by norm_num : (0 : ℝ) < 21)
    linarith
  -- log n ≤ (x - 14)/3
  have hlog_n_bound : Real.log (n : ℝ) ≤ (x - 14) / 3 := by
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos_d : (d : ℝ) ≠ 0 := by linarith
    have hpos_n : (n : ℝ) ≠ 0 := by linarith
    have h_log_mul : Real.log ((d : ℝ) * n) = Real.log (d : ℝ) + Real.log (n : ℝ) :=
      Real.log_mul hpos_d hpos_n
    have hlog_d_nonneg : 0 ≤ Real.log (d : ℝ) :=
      Real.log_nonneg hd'
    rw [h_log_mul] at hx14
    linarith
  -- log M ≤ (1/2) * log n (since M ≤ √n and both ≥ 1)
  have hlog_M_bound : Real.log M ≤ (1/2 : ℝ) * Real.log (n : ℝ) := by
    have hM_nonneg : 0 ≤ M := by linarith
    have hn_nonneg : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
    have hM_sq_le_n : M ^ 2 ≤ (n : ℝ) := by
      calc
        M ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 := by nlinarith
        _ = (n : ℝ) := Real.sq_sqrt hn_nonneg
    have hM_sq_pos : 0 < M ^ 2 := by
      have : 0 < M := by linarith
      positivity
    have hn_pos : 0 < (n : ℝ) := by linarith
    have h_log_M_sq : Real.log (M ^ 2) = 2 * Real.log M := by
      rw [Real.log_pow, Nat.cast_ofNat]
    have h_log_n : Real.log (M ^ 2) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hM_sq_pos hM_sq_le_n
    rw [h_log_M_sq] at h_log_n
    linarith
  -- log de = -x
  have hlog_de : Real.log de = -x := by
    rw [hx, Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by linarith : de ≠ 0), Real.log_one]
    ring
  -- Decompose the log expression
  have hlog_expr : Real.log (4 * (n * C) * M / (de / k)) =
      Real.log 4 + Real.log (n : ℝ) + Real.log C + Real.log M + Real.log k + x := by
    have hpos_4 : (4 : ℝ) ≠ 0 := by norm_num
    have hpos_n : (n : ℝ) ≠ 0 := by
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hpos_C : C ≠ 0 := by linarith
    have hpos_M : M ≠ 0 := by linarith
    have hpos_k : k ≠ 0 := by linarith
    have hpos_de : de ≠ 0 := by linarith
    have hpos_nC : (n : ℝ) * C ≠ 0 := mul_ne_zero hpos_n hpos_C
    have hpos_4nC : 4 * ((n : ℝ) * C) ≠ 0 := mul_ne_zero hpos_4 hpos_nC
    have hpos_4nCM : 4 * ((n : ℝ) * C) * M ≠ 0 := mul_ne_zero hpos_4nC hpos_M
    have hpos_de_div_k : de / k ≠ 0 := div_ne_zero hpos_de hpos_k
    rw [Real.log_div hpos_4nCM hpos_de_div_k]
    rw [Real.log_mul hpos_4nC hpos_M]
    rw [Real.log_mul hpos_4 hpos_nC]
    rw [Real.log_mul hpos_n hpos_C]
    rw [Real.log_div hpos_de hpos_k]
    rw [hlog_de]
    ring
  -- Now combine the bounds
  rw [hlog_expr]
  have hk_bound : Real.log k ≤ Real.log 21 :=
    Real.log_le_log (by linarith) hk
  have h_total : Real.log 4 + Real.log (n : ℝ) + Real.log C + Real.log M + Real.log k + x ≤ 7 * (d : ℝ) * x := by
    have hsum : Real.log 4 + Real.log (n : ℝ) + Real.log C + Real.log M + Real.log k + x ≤
        2 + (x - 14)/3 + 5*(d:ℝ)*x + (1/2)*((x - 14)/3) + 5 + x := by
      linarith
    have hsimp : 2 + (x - 14)/3 + 5*(d:ℝ)*x + (1/2)*((x - 14)/3) + 5 + x ≤ 7*(d:ℝ)*x := by
      have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hx_nonneg : 0 ≤ x := by linarith
      nlinarith
    linarith
  exact h_total

end AdversarialBco.Poly.EvSI
