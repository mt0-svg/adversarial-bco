/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Poly.Df2EvSIRound
public import AdversarialBco.Poly.CoverProof
public import AdversarialBco.Poly.Df2SIFactsProof

@[expose] public section

/-!
# The event S-DF: the parts

The parts of Lemma S-DF (with `P̄`): on every instance of setting (E), the event G holds and S-DF fails with
probability at most `δ_e/7`.

On a path with the hypotheses of DET without the events (`DetBase`), at a round `t ≤ τ`, with
`A_t = ∑_{u ≤ t} (ŝ''_u - s''_u(μ_u))`:

* `P' - P̄_{t+1} = η κ A_t` (`Pn_sub_PBar`);
* `q_t(v) = 2 vᵀ P̄_t v` dominates `vᵀ P_s v` for `s ≤ t` and `4 δ |v|² ≤ q_t(v) ≤ |v|²/δ`;
* on G, `|vᵀ ŝ''_s v| + |vᵀ s''_s(μ_s) v| ≤ Rc vᵀ P_s v` (`round_le`).

Lemma U (`lemmaU_setE`) runs over a net `C` of the unit ball at scale `δ⁴` with the directions
`phiH (fun _ => c)`, `κ = δ⁻²`, `δ' = δ/7`, the variance cap `(λ κ₀)² q² Xv` (Lemma TR with `√T = 16 x`, the sum of
the second moments, the fourth moment) and the range cap `Rc q + δ²`. On G and not S-DF, a unit direction `u` and a
round `t ≤ τ` break the bound; the net point next to `u` lies in the bad event of Lemma U (`sdf_final`).
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Matrix

namespace AdversarialBco.Poly.EvSI.SDF

open Layer2

variable {d : ℕ}

/-! ## Matrices -/

theorem quad_growth {d : ℕ} (P A : Matrix (Fin d) (Fin d) ℝ) (M a : ℝ) (hM : 0 ≤ M)
    (hA : ∀ w, (A *ᵥ w) ⬝ᵥ (A *ᵥ w) ≤ M * (w ⬝ᵥ w)) (hP : ∀ w, (P *ᵥ w) ⬝ᵥ (P *ᵥ w) ≤ M * (w ⬝ᵥ w))
    (v z : Fin d → ℝ) :
    |a * (((P *ᵥ (A *ᵥ z)) ⬝ᵥ v) ^ 2 - v ⬝ᵥ (P *ᵥ v))| ≤ |a| * (v ⬝ᵥ v) * (M ^ 2 * d + Real.sqrt M) * (1 + ‖z‖) ^ 2 := by
  have h_dot_nonneg : ∀ (x : Fin d → ℝ), 0 ≤ x ⬝ᵥ x := by
    intro x
    have hsum : x ⬝ᵥ x = ∑ i : Fin d, x i * x i := rfl
    rw [hsum]
    refine Finset.sum_nonneg (fun i _ => ?_)
    have : 0 ≤ x i * x i := by
      nlinarith [sq_nonneg (x i)]
    exact this
  have h_sq_nonneg : ∀ (x : ℝ), 0 ≤ x ^ 2 := by
    intro x; nlinarith [sq_nonneg x]
  set w := P *ᵥ (A *ᵥ z) with hw
  set X := (w ⬝ᵥ v) ^ 2 with hX
  set Y := v ⬝ᵥ (P *ᵥ v) with hY
  have hX_nonneg : 0 ≤ X := h_sq_nonneg _
  have hY_sq_le : Y ^ 2 ≤ M * ((v ⬝ᵥ v) ^ 2) := by
    calc
      Y ^ 2 = (v ⬝ᵥ (P *ᵥ v)) ^ 2 := rfl
      _ ≤ (v ⬝ᵥ v) * ((P *ᵥ v) ⬝ᵥ (P *ᵥ v)) := by
        -- Cauchy-Schwarz
        have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) v (P *ᵥ v)
        simpa [dotProduct, sq] using this
      _ ≤ (v ⬝ᵥ v) * (M * (v ⬝ᵥ v)) := by
        refine mul_le_mul_of_nonneg_left (hP v) (h_dot_nonneg _)
      _ = M * ((v ⬝ᵥ v) ^ 2) := by ring
  have hY_abs_le : |Y| ≤ Real.sqrt M * (v ⬝ᵥ v) := by
    have h_nonneg_sqrtM : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
    have h_nonneg_dotvv : 0 ≤ v ⬝ᵥ v := h_dot_nonneg _
    have h_sq : |Y| ^ 2 ≤ (Real.sqrt M * (v ⬝ᵥ v)) ^ 2 := by
      calc
        |Y| ^ 2 = Y ^ 2 := by rw [sq_abs]
        _ ≤ M * ((v ⬝ᵥ v) ^ 2) := hY_sq_le
        _ = (Real.sqrt M) ^ 2 * ((v ⬝ᵥ v) ^ 2) := by rw [Real.sq_sqrt hM]
        _ = (Real.sqrt M * (v ⬝ᵥ v)) ^ 2 := by ring
    have h_nonneg_absY : 0 ≤ |Y| := abs_nonneg _
    have h_nonneg_rhs : 0 ≤ Real.sqrt M * (v ⬝ᵥ v) :=
      mul_nonneg h_nonneg_sqrtM h_nonneg_dotvv
    nlinarith
  have hX_sq_le : X ≤ M ^ 2 * ((z ⬝ᵥ z) * (v ⬝ᵥ v)) := by
    calc
      X = (w ⬝ᵥ v) ^ 2 := rfl
      _ ≤ (w ⬝ᵥ w) * (v ⬝ᵥ v) := by
        have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) w v
        simpa [dotProduct, sq] using this
      _ ≤ (M * ((A *ᵥ z) ⬝ᵥ (A *ᵥ z))) * (v ⬝ᵥ v) := by
        refine mul_le_mul_of_nonneg_right (hP (A *ᵥ z)) (h_dot_nonneg _)
      _ ≤ (M * (M * (z ⬝ᵥ z))) * (v ⬝ᵥ v) := by
        have htemp := mul_le_mul_of_nonneg_right (hA z) (h_dot_nonneg v)
        -- htemp: (A*z)⬝(A*z) * (v⬝v) ≤ (M * (z⬝z)) * (v⬝v)
        have hM_nonneg : 0 ≤ M := hM
        have hprod_nonneg : 0 ≤ M * (v ⬝ᵥ v) := mul_nonneg hM_nonneg (h_dot_nonneg _)
        nlinarith
      _ = M ^ 2 * ((z ⬝ᵥ z) * (v ⬝ᵥ v)) := by ring
  have h_dotzz_le : z ⬝ᵥ z ≤ (d : ℝ) * (‖z‖ ^ 2) := by
    have hsum : z ⬝ᵥ z = ∑ i : Fin d, z i * z i := rfl
    rw [hsum]
    calc
      ∑ i : Fin d, z i * z i = ∑ i : Fin d, (z i) ^ 2 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
      _ ≤ ∑ i : Fin d, (‖z‖ ^ 2) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        have hzi_sq : (z i) ^ 2 ≤ ‖z‖ ^ 2 := by
          have h_abs_zi : |z i| ≤ ‖z‖ := norm_le_pi_norm z i
          have h_nonneg_norm : 0 ≤ ‖z‖ := norm_nonneg _
          have h_nonneg_abs : 0 ≤ |z i| := abs_nonneg _
          have h_sq_abs : |z i| ^ 2 = (z i) ^ 2 := sq_abs _
          have h_sq_le : |z i| ^ 2 ≤ ‖z‖ ^ 2 := by
            nlinarith
          rw [← h_sq_abs]
          exact h_sq_le
        exact hzi_sq
      _ = (Finset.card (Finset.univ : Finset (Fin d))) • (‖z‖ ^ 2) := by simp
      _ = (d : ℝ) * (‖z‖ ^ 2) := by simp
  have h_dotzz_le' : z ⬝ᵥ z ≤ (d : ℝ) * ((1 + ‖z‖) ^ 2) := by
    calc
      z ⬝ᵥ z ≤ (d : ℝ) * (‖z‖ ^ 2) := h_dotzz_le
      _ ≤ (d : ℝ) * ((1 + ‖z‖) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by simp)
        have h_nonneg_norm : 0 ≤ ‖z‖ := norm_nonneg _
        nlinarith
  calc
    |a * (X - Y)| = |a| * |X - Y| := by rw [abs_mul]
    _ ≤ |a| * (|X| + |Y|) := by
      refine mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
    _ = |a| * (X + |Y|) := by rw [abs_of_nonneg hX_nonneg]
    _ = |a| * X + |a| * |Y| := by ring
    _ ≤ |a| * (M ^ 2 * ((z ⬝ᵥ z) * (v ⬝ᵥ v))) + |a| * (Real.sqrt M * (v ⬝ᵥ v)) := by
      refine add_le_add ?_ ?_
      · refine mul_le_mul_of_nonneg_left hX_sq_le (abs_nonneg _)
      · refine mul_le_mul_of_nonneg_left hY_abs_le (abs_nonneg _)
    _ = |a| * (v ⬝ᵥ v) * (M ^ 2 * (z ⬝ᵥ z) + Real.sqrt M) := by ring
    _ ≤ |a| * (v ⬝ᵥ v) * (M ^ 2 * ((d : ℝ) * ((1 + ‖z‖) ^ 2)) + Real.sqrt M) := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (h_dot_nonneg _))
      have htemp : M ^ 2 * (z ⬝ᵥ z) ≤ M ^ 2 * ((d : ℝ) * ((1 + ‖z‖) ^ 2)) := by
        have hM_sq_nonneg : 0 ≤ M ^ 2 := by nlinarith
        refine mul_le_mul_of_nonneg_left h_dotzz_le' hM_sq_nonneg
      nlinarith
    _ = |a| * (v ⬝ᵥ v) * ((M ^ 2 * (d : ℝ)) * ((1 + ‖z‖) ^ 2) + Real.sqrt M) := by ring
    _ ≤ |a| * (v ⬝ᵥ v) * ((M ^ 2 * (d : ℝ)) * ((1 + ‖z‖) ^ 2) + Real.sqrt M * ((1 + ‖z‖) ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (h_dot_nonneg _))
      have h_one_le : 1 ≤ (1 + ‖z‖) ^ 2 := by
        have h_nonneg_norm : 0 ≤ ‖z‖ := norm_nonneg _
        nlinarith
      nlinarith [Real.sqrt_nonneg M]
    _ = |a| * (v ⬝ᵥ v) * ((M ^ 2 * (d : ℝ) + Real.sqrt M) * ((1 + ‖z‖) ^ 2)) := by ring
    _ = |a| * (v ⬝ᵥ v) * (M ^ 2 * d + Real.sqrt M) * (1 + ‖z‖) ^ 2 := by ring

theorem shh_quad_generic {d : ℕ} (P A S : Matrix (Fin d) (Fin d) ℝ) (hP : P.PosSemidef)
    (hAA : A * Aᵀ = S) (hSP : S * P = 1) (a : ℝ) (ξ w : Fin d → ℝ) :
    |a * (((P *ᵥ (A *ᵥ ξ)) ⬝ᵥ w) ^ 2 - w ⬝ᵥ (P *ᵥ w))| ≤ |a| * (ξ ⬝ᵥ ξ + 1) * (w ⬝ᵥ (P *ᵥ w)) := by
  have hPt : Pᵀ = P := by
    have h := hP.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  set b := Aᵀ *ᵥ (P *ᵥ w) with hb
  have h1 : (P *ᵥ (A *ᵥ ξ)) ⬝ᵥ w = ξ ⬝ᵥ b := by
    rw [hb, dotProduct_comm, dotProduct_mulVec, dotProduct_mulVec, dotProduct_comm, Matrix.mulVec_transpose,
      ← hPt, Matrix.vecMul_transpose, hPt]
  have h2 : b ⬝ᵥ b = w ⬝ᵥ (P *ᵥ w) := by
    rw [hb, dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hAA, Matrix.mulVec_mulVec, hSP,
      Matrix.one_mulVec, dotProduct_comm]
  have hCS : (ξ ⬝ᵥ b) ^ 2 ≤ (ξ ⬝ᵥ ξ) * (b ⬝ᵥ b) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ ξ b
    simpa only [dotProduct, pow_two] using this
  have hY : 0 ≤ w ⬝ᵥ (P *ᵥ w) := by
    have := hP.dotProduct_mulVec_nonneg w
    simpa using this
  have hξ : 0 ≤ ξ ⬝ᵥ ξ := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (ξ i)
  rw [h1, abs_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg a)
  rw [h2] at hCS
  have hX : 0 ≤ (ξ ⬝ᵥ b) ^ 2 := sq_nonneg _
  rw [abs_le]; constructor <;> nlinarith

/-- `uᵀ M u - cᵀ M c = (u - c)ᵀ M (u + c)` for a symmetric `M`. -/
theorem quad_sub_eq (M : Matrix (Fin d) (Fin d) ℝ) (hM : Mᵀ = M) (u c : Fin d → ℝ) :
    df2Sq M u - df2Sq M c = (u - c) ⬝ᵥ (M *ᵥ (u + c)) := by
  unfold df2Sq
  have h : c ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ (M *ᵥ c) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]
  rw [sub_dotProduct, mulVec_add, dotProduct_add, dotProduct_add, h]; ring

theorem quad_sub_le (M : Matrix (Fin d) (Fin d) ℝ) (hM : Mᵀ = M) (K : ℝ)
    (hK : ∀ v, |df2Sq M v| ≤ K * (v ⬝ᵥ v)) (u c : Fin d → ℝ) :
    |df2Sq M u - df2Sq M c| ≤ K * (Real.sqrt ((u - c) ⬝ᵥ (u - c)) * Real.sqrt ((u + c) ⬝ᵥ (u + c))) := by
  rw [quad_sub_eq M hM]; exact bilin_le_of_quad M hM K hK _ _

theorem df2Sq_vecMulVec (u v : Fin d → ℝ) : df2Sq (vecMulVec u u) v = (u ⬝ᵥ v) ^ 2 := by
  simp only [df2Sq, vecMulVec_mulVec]
  rw [op_smul_eq_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm v u]; ring


/-! ## The path up to the stopping time -/

/-- `A_t = ∑_{u ≤ t} (ŝ''_u - s''_u(μ_u))`. -/
noncomputable def At (c : Df2Ctx d) (π : Df2Path d) (t : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ u ∈ Finset.range (t + 1), (c.shh π u - c.sHess π u)

/-- `vᵀ ŝ''_s v = λ κ₀ Y_s (⟨P_s A_s ξ_s, v⟩² - vᵀ P_s v)`. -/
theorem shh_quad (c : Df2Ctx d) (π : Df2Path d) (s : ℕ) (w : Fin d → ℝ) :
    df2Sq (c.shh π s) w = c.p.lam * c.p.k0 * c.Y π s *
      ((((c.st π s).P *ᵥ ((c.st π s).A *ᵥ π.xi s)) ⬝ᵥ w) ^ 2 - w ⬝ᵥ ((c.st π s).P *ᵥ w)) := by
  unfold Df2Ctx.shh
  rw [sq_smul, sq_sub, df2Sq_vecMulVec]
  rfl

section path

variable {c : Df2Ctx d} {δ : ℝ} {π : Df2Path d} {m : ℕ}

theorem Pn_sub_PBar (H : DetBase c δ π m) {t : ℕ} (ht : t ≤ c.tau π m) :
    c.Pn π t - c.PBar π (t + 1) = (c.p.eta * c.p.kap) • At c π t := by
  have hI := H.stInv_le_tau t ht
  have h0 : c.PBar π 0 = (c.st π 0).P := rfl
  rw [Df2Ctx.Pn_eq, hI.Pf, Df2Ctx.PBar_eq_sum, h0, At, Finset.sum_sub_distrib,
    Finset.sum_range_succ (fun u => c.shh π u)]
  module

theorem PBar_quad_mono (H : DetBase c δ π m) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ c.tau π m) (v : Fin d → ℝ) :
    df2Sq (c.PBar π s) v ≤ df2Sq (c.PBar π t) v := by
  induction t with
  | zero => rw [Nat.le_zero.1 hst]
  | succ k ih =>
    rcases Nat.lt_or_ge s (k + 1) with h | h
    · have hk : k ≤ c.tau π m := by omega
      have h1 := ih (by omega) hk
      rw [Df2Ctx.PBar_succ, sq_add, sq_smul]
      have h2 := sq_nonneg_of_psd (H.sHess_psd hk) v
      have h3 := H.kap_pos
      nlinarith
    · rw [show s = k + 1 by omega]

/-- `vᵀ P_s v ≤ q_t(v) = 2 vᵀ P̄_t v` for `s ≤ t ≤ τ`. -/
theorem P_quad_le (H : DetBase c δ π m) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ c.tau π m) (v : Fin d → ℝ) :
    df2Sq (c.st π s).P v ≤ 2 * df2Sq (c.PBar π t) v := by
  have hI := H.stInv_le_tau s (hst.trans ht)
  have h1 := sq_le_of_psd hI.pbh v
  rw [sq_smul] at h1
  linarith [PBar_quad_mono H hst ht v]

theorem PBar_quad_lower (H : DetBase c δ π m) {t : ℕ} (ht : t ≤ c.tau π m) (v : Fin d → ℝ) :
    2 * c.p.δe * (v ⬝ᵥ v) ≤ df2Sq (c.PBar π t) v := by
  have h := sq_le_of_psd (H.stInv_le_tau t ht).pbd v
  rw [sq_smul, sq_smul, sq_one] at h
  linarith

theorem PBar_quad_upper (H : DetBase c δ π m) {t : ℕ} (ht : t ≤ c.tau π m) (v : Fin d → ℝ) :
    2 * df2Sq (c.PBar π t) v ≤ c.p.δe⁻¹ * (v ⬝ᵥ v) := by
  have h := sq_le_of_psd (H.stInv_le_tau t ht).pb2 v
  rw [sq_smul, sq_smul, sq_one] at h
  linarith

theorem PBar_symm (H : DetBase c δ π m) {t : ℕ} (ht : t ≤ c.tau π m) : (c.PBar π t)ᵀ = c.PBar π t :=
  transpose_of_psd (H.PBar_psd ht)

theorem At_symm (H : DetBase c δ π m) {t : ℕ} (ht : t ≤ c.tau π m) : (At c π t)ᵀ = At c π t := by
  unfold At
  rw [transpose_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hut : u ≤ c.tau π m := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hu)).trans ht
  have hI := H.stInv_le_tau u hut
  have hs2 : (c.sHess π u)ᵀ = c.sHess π u := hessM_transpose _ (H.si_at hut).c2 _
  rw [transpose_sub, hs2]
  congr 1
  unfold Df2Ctx.shh
  rw [transpose_smul, transpose_sub, transpose_vecMulVec, P_symm hI]

/-- X6 at `μ_s`: `|vᵀ s''_s(μ_s) v| ≤ λ (8/ε)/(1 - λ) (2 d σ²)^{1/2} vᵀ P_s v`. -/
theorem sHess_quad_le (H : DetBase c δ π m) {s : ℕ} (hs : s ≤ c.tau π m) (w : Fin d → ℝ) :
    |df2Sq (c.sHess π s) w| ≤
      c.p.lam * (8 / c.p.eps) / (1 - c.p.lam) * Real.sqrt (2 * d * c.p.sig2) * df2Sq (c.st π s).P w := by
  have h := (H.si_at hs).hess2 (WithLp.toLp 2 (c.st π s).mu) w
  rwa [H.AAinv hs] at h

end path


/-! ## One round of the context at the parameters -/

/-- The bound of the direction `phiH (fun _ => v)` on the bound condition. -/
noncomputable def kPhi (p : Df2OPar) (d : ℕ) (M : ℝ) (v : Fin d → ℝ) : ℝ :=
  |p.lam * p.k0| * (v ⬝ᵥ v) * (M ^ 2 * d + Real.sqrt M)

theorem kPhi_nonneg (p : Df2OPar) (d : ℕ) (M : ℝ) (v : Fin d → ℝ) : 0 ≤ kPhi p d M v := by
  unfold kPhi; have := dot_self_nonneg' v; positivity

end AdversarialBco.Poly.EvSI.SDF
