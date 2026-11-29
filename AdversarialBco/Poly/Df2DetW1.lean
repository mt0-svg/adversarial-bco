/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Poly.Df2DetAcc

@[expose] public section

/-!
# DET, (W1) of the restart-wrapper lemma at `τ`

For `x ∈ K_ε`, `eReg_τ(x) ≤ sReg_τ(x) + 1 + d L/(η λ)`. Each round: the play shift
(`E_{p'} e - s(μ) = (1 - λ)(E_p e - s(μ))`), prop:lower (X3) with a nonnegative right side, `s ≤ e` (X7); the trace
term by the log-determinant lemma (`ld_core` with `H_u = η κ s''_u ≤ P̄_u`, from X6, `P_u ≤ 2 P̄_u` and row R6) and
`Σ_u ≤ 2 P̄_u⁻¹`;
the terms `2 δ_e d/λ` sum to at most 1 (condition c2dl).
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix

namespace AdversarialBco.Poly

open Layer2

namespace DetBase

variable {d : ℕ} {c : Df2Ctx d} {δ : ℝ} {π : Df2Path d} {m : ℕ}

theorem PBar_posDef (H : DetBase c δ π m) {u : ℕ} (hu : u ≤ c.tau π m) :
    ((1 / 2 : ℝ) • c.PBar π u).PosDef ∧ (c.PBar π u).PosDef := by
  have h1 := posDef_of_sub H.rows.pos_de (H.stInv_le_tau u hu).pbd
  refine ⟨h1, ?_⟩
  have := h1.smul (two_pos : (0 : ℝ) < 2)
  rwa [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] at this

/-- `η κ s''_u ≤ P̄_u` for `u ≤ τ`. -/
theorem H_le_PBar (H : DetBase c δ π m) {u : ℕ} (hu : u ≤ c.tau π m) :
    (c.PBar π u - (c.p.eta * c.p.kap) • c.sHess π u).PosSemidef := by
  have hI := H.stInv_le_tau u hu
  have hsi := H.si_at hu
  have hpsd := H.sHess_psd hu
  have hPB := H.PBar_psd hu
  apply psd_of_sq (hPB.1.sub (herm_smul _ hpsd.1))
  intro v
  rw [sq_sub, sq_smul]
  have h1 : df2Sq (c.sHess π u) v ≤
      c.p.lam * (8 / c.p.eps) / (1 - c.p.lam) * Real.sqrt (2 * d * c.p.sig2) * df2Sq (c.st π u).P v := by
    have := le_of_abs_le (hsi.hess2 (WithLp.toLp 2 (c.st π u).mu) v)
    rwa [H.AAinv hu] at this
  have h2 := sq_le_of_psd hI.pbh v
  rw [sq_smul] at h2
  have hP0 := sq_nonneg_of_psd hI.pd.posSemidef v
  have hl := H.rows.lam_le
  have hl0 := H.rows.pos_lam
  have he := H.rows.pos_eps
  have hK : c.p.eta * c.p.kap * (c.p.lam * (8 / c.p.eps) / (1 - c.p.lam) * Real.sqrt (2 * d * c.p.sig2)) ≤
      1 / 2 := by
    have r6 := H.rows.r6
    rw [H.kap]
    have e : c.p.eta * (1 / 4) * (c.p.lam * (8 / c.p.eps) / (1 - c.p.lam) * Real.sqrt (2 * d * c.p.sig2)) =
        (8 * c.p.eta * c.p.lam * Real.sqrt (2 * d * c.p.sig2) / c.p.eps) / (4 * (1 - c.p.lam)) := by
      field_simp
    rw [e, div_le_iff₀ (by linarith)]
    nlinarith
  have hek := H.kap_pos
  have h3 : c.p.eta * c.p.kap * df2Sq (c.sHess π u) v ≤ df2Sq (c.PBar π u) v := by
    calc c.p.eta * c.p.kap * df2Sq (c.sHess π u) v
        ≤ c.p.eta * c.p.kap * (c.p.lam * (8 / c.p.eps) / (1 - c.p.lam) * Real.sqrt (2 * d * c.p.sig2) *
            df2Sq (c.st π u).P v) := mul_le_mul_of_nonneg_left h1 hek.le
      _ = c.p.eta * c.p.kap * (c.p.lam * (8 / c.p.eps) / (1 - c.p.lam) * Real.sqrt (2 * d * c.p.sig2)) *
            df2Sq (c.st π u).P v := by ring
      _ ≤ 1 / 2 * df2Sq (c.st π u).P v := mul_le_mul_of_nonneg_right hK hP0
      _ ≤ df2Sq (c.PBar π u) v := by linarith
  linarith

/-- `tr(s''_u Σ_u) ≤ 2 tr(s''_u P̄_u⁻¹)`. -/
theorem trace_S_le (H : DetBase c δ π m) {u : ℕ} (hu : u ≤ c.tau π m) :
    (c.sHess π u * ((c.st π u).A * (c.st π u).Aᵀ)).trace ≤ 2 * (c.sHess π u * (c.PBar π u)⁻¹).trace := by
  have hI := H.stInv_le_tau u hu
  obtain ⟨hh, hPpd⟩ := H.PBar_posDef hu
  have hS : (c.st π u).S = (c.st π u).P⁻¹ := (Matrix.inv_eq_left_inv hI.SP).symm
  have hinv := inv_antitone _ _ hh hI.pd hI.pbl
  have htr := trace_mul_nonneg _ _ (H.sHess_psd hu) hinv
  rw [Matrix.mul_sub, Matrix.trace_sub, sub_nonneg] at htr
  have hdet : IsUnit (c.PBar π u).det := isUnit_iff_ne_zero.2 hPpd.det_pos.ne'
  have e : ((1 / 2 : ℝ) • c.PBar π u)⁻¹ = (2 : ℝ) • (c.PBar π u)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.nonsing_inv_mul _ hdet]
    norm_num
  rw [e, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at htr
  rw [hI.AA, hS]
  exact htr

end DetBase

end AdversarialBco.Poly
