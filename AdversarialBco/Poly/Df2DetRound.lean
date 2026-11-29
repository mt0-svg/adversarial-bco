/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Poly.Df2DetState

@[expose] public section

/-!
# DET, the rounds up to the stopping time

On the event G, at every round `s ≤ τ`: the play is in `K~`,
`|Y_s| ≤ L/(2ε)`, `|ξ_s|² ≤ (32/9) d log(1/δ_e)`, `a_s ≥ 1/2` and `q_s ≥ 1/4`. The closure: condition 3 at
`τ`, from S-DF, the monotonicity of `P̄` and X8 (condition (d)). So conditions 2 and 3 hold at every round `s ≤ τ`, the
update `P'` is positive definite with inverse `Σ'` and factor `A'` there (the rank-one round lemma), and the first two
guards do not
act.
-/

open Matrix MeasureTheory
open scoped Matrix

namespace AdversarialBco.Poly

open Layer2

theorem herm_smul {d : ℕ} (a : ℝ) {M : Matrix (Fin d) (Fin d) ℝ} (h : M.IsHermitian) : (a • M).IsHermitian :=
  h.smul rfl

namespace Df2Ctx

variable {d : ℕ} (c : Df2Ctx d) (π : Df2Path d)

/-- Condition 3 of the stopping time at round `s`. -/
def C3 (s : ℕ) : Prop :=
  ((1 / 2 : ℝ) • c.PBar π (s + 1) - c.p.δe • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
    (c.Pn π s - (1 / 2 : ℝ) • c.PBar π (s + 1)).PosSemidef ∧
    ((2 : ℝ) • c.PBar π (s + 1) - c.Pn π s).PosSemidef ∧
    (c.p.δe⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) - (2 : ℝ) • c.PBar π (s + 1)).PosSemidef

theorem PBar_eq_sum (t : ℕ) :
    c.PBar π t = c.PBar π 0 + (c.p.eta * c.p.kap) • ∑ u ∈ Finset.range t, c.sHess π u := by
  induction t with
  | zero => simp
  | succ t ih => rw [PBar_succ, ih, Finset.sum_range_succ, smul_add, add_assoc]

theorem vecMulVec_psd (u : Fin d → ℝ) : (vecMulVec u u).PosSemidef := by
  simpa using Matrix.posSemidef_vecMulVec_self_star u

theorem Pn_herm (s : ℕ) (hP : (c.st π s).P.IsHermitian) : (c.Pn π s).IsHermitian :=
  (herm_smul _ hP).add (herm_smul _ (vecMulVec_psd (c.u π s)).isHermitian)

end Df2Ctx

/-! ## Arithmetic -/

theorem trace_le_of_psd {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} {a : ℝ}
    (h : (a • (1 : Matrix (Fin d) (Fin d) ℝ) - P).PosSemidef) : P.trace ≤ d / a⁻¹ := by
  have := h.trace_nonneg
  rw [trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at this
  rw [div_inv_eq_mul]; linarith

/-- The arithmetic of the closure: `2 (1/σ² + η κ N β) ≤ 1/δ` with `β = λ (8/ε)/(1 - λ) (d/δ)^{1/2}`, `N ≤ n`, under
`4 δ/σ² ≤ 1` and `16 η λ n (d δ)^{1/2}/ε ≤ 1`. -/
theorem closure_arith (σ2 δ η κ l ε d n N : ℝ) (hσ : 0 < σ2) (hδ : 0 < δ) (hη : 0 ≤ η) (hl0 : 0 < l)
    (hl : l ≤ 1 / 2) (hε : 0 < ε) (hd : 0 ≤ d) (hκ : κ = 1 / 4) (hN : N ≤ n) (hN0 : 0 ≤ N)
    (c4 : 4 * δ / σ2 ≤ 1) (c16 : 16 * η * l * n * Real.sqrt (d * δ) / ε ≤ 1) :
    2 * (σ2⁻¹ + η * κ * N * (l * (8 / ε) / (1 - l) * Real.sqrt (d / δ))) ≤ δ⁻¹ := by
  set s := Real.sqrt (d / δ) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsδ : s * δ = Real.sqrt (d * δ) := by
    have h := Real.sqrt_mul (div_nonneg hd hδ.le) (δ * δ)
    rw [Real.sqrt_mul_self hδ.le, show d / δ * (δ * δ) = d * δ by field_simp] at h
    rw [hs, ← h]
  have h1l : 0 < 1 - l := by linarith
  have hn0 : 0 ≤ n := hN0.trans hN
  have hinv : 1 / (1 - l) ≤ 2 := by rw [div_le_iff₀ h1l]; linarith
  have hσ' : σ2⁻¹ ≤ (4 * δ)⁻¹ := by
    rw [div_le_one hσ] at c4; exact inv_anti₀ (by positivity) c4
  have key : η * κ * N * (l * (8 / ε) / (1 - l) * s) ≤ 4 * η * l * n * s / ε := by
    rw [hκ]
    have e1 : η * (1 / 4) * N * (l * (8 / ε) / (1 - l) * s) = 2 * η * l * N * s / ε * (1 / (1 - l)) := by
      field_simp; ring
    rw [e1]
    have h2 : 2 * η * l * N * s / ε ≤ 2 * η * l * n * s / ε := by gcongr
    calc 2 * η * l * N * s / ε * (1 / (1 - l)) ≤ 2 * η * l * n * s / ε * 2 := by
          apply mul_le_mul h2 hinv (div_nonneg zero_le_one h1l.le) (by positivity)
      _ = 4 * η * l * n * s / ε := by ring
  have key2 : 4 * η * l * n * s / ε = (16 * η * l * n * Real.sqrt (d * δ) / ε) / (4 * δ) := by
    rw [← hsδ]; field_simp; ring
  have h3 : (16 * η * l * n * Real.sqrt (d * δ) / ε) / (4 * δ) ≤ 1 / (4 * δ) := by
    gcongr
  have h4 : (4 * δ)⁻¹ = δ⁻¹ / 4 := by rw [mul_inv]; ring
  rw [one_div] at h3
  linarith

namespace DetBase

variable {d : ℕ} {c : Df2Ctx d} {δ : ℝ} {π : Df2Path d} {m : ℕ}

theorem Le_eq (H : DetBase c δ π m) : c.p.Le = 36 * Real.log (1 / c.p.δe) := by rw [H.Le]; rfl

theorem x_ge (H : DetBase c δ π m) : 14 ≤ Real.log (1 / c.p.δe) := by
  have h := H.rows.cx
  have : 0 ≤ Real.log ((d : ℝ) * c.n) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by exact_mod_cast H.hd) (by exact_mod_cast H.hn))
  linarith

theorem one_le_Le (H : DetBase c δ π m) : 1 ≤ c.p.Le := by
  rw [H.Le_eq]; have := H.x_ge; linarith

theorem kap_pos (H : DetBase c δ π m) : 0 < c.p.eta * c.p.kap := mul_pos H.rows.pos_eta (by rw [H.kap]; norm_num)

theorem k0_pos (H : DetBase c δ π m) : 0 < c.p.k0 := by
  rw [H.k0]; have := H.rows.lam_le; apply inv_pos.2; nlinarith

theorem le_tau_lt (H : DetBase c δ π m) {s : ℕ} (hs : s ≤ c.tau π m) : s < m := lt_of_le_of_lt hs H.tau_lt

end DetBase

namespace DetBase

variable {d : ℕ} {c : Df2Ctx d} {δ : ℝ} {π : Df2Path d} {m : ℕ}

/-! ### The closure -/

theorem sHess_psd (H : DetBase c δ π m) {u : ℕ} (hu : u ≤ c.tau π m) : (c.sHess π u).PosSemidef := by
  have hsi := H.si (H.le_tau_lt hu) (H.stOK_of_stInv (H.stInv_le_tau u hu))
  exact hess_psd _ hsi.c2 hsi.convex _

/-- X8 at `μ_u`. -/
theorem sHess_le (H : DetBase c δ π m) {u : ℕ} (hu : u ≤ c.tau π m) (v : Fin d → ℝ) :
    df2Sq (c.sHess π u) v ≤
      c.p.lam * (8 / c.p.eps) / (1 - c.p.lam) * Real.sqrt (d / c.p.δe) * (v ⬝ᵥ v) := by
  have hsi := H.si (H.le_tau_lt hu) (H.stOK_of_stInv (H.stInv_le_tau u hu))
  exact le_of_abs_le (hsi.hess1 _ v)

theorem PBar_psd (H : DetBase c δ π m) {s : ℕ} (hs : s ≤ c.tau π m) : (c.PBar π s).PosSemidef := by
  have h := (H.stInv_le_tau s hs).pbd.add (psd_smul_one H.rows.pos_de.le)
  rw [sub_add_cancel] at h
  have := h.smul (by norm_num : (0 : ℝ) ≤ 2)
  rwa [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] at this

end DetBase

end AdversarialBco.Poly
