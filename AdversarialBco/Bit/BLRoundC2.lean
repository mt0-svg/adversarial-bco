/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Bit.BLRoundC1
public import AdversarialBco.Bit.BLRoundC2Alg

@[expose] public section

/-!
# Piece C, part C2: the test call, the fire decision and line μ

The lemmas of SEL, VAL and GUARD with E12 to E16 and E18 against P°'s round `s`: the bound of P°'s linear term
(`wn_le`), the gap of P°'s convex quadratic (`gap_pack`), P°'s test (`refTest_F`, `refTest_h`, `refTest_P`) and its
statistic (`xi_ell`, `xi_lip`), the facts on P°'s new matrix (`Pn_zz`, `Pn_symm`, `Pn_psd`, `Pn_lower`,
`Pn_mulVec_le`), the state of the previous round (`prev_round`), the accuracy `eT = 1` of the test call (`eT_one`,
`aT_arith`) and P°'s test point from BL's (`selV`).
-/

namespace AdversarialBco.Bit.BLP.RC

open AdversarialBco.Poly
open AdversarialBco.Poly.LeanAp (oNorm_eq oNorm_add_le oNorm_sub_le oNorm_smul abs_dot_le oNorm_sq oNorm_nonneg
  oNorm_neg oNorm_sub_comm)
open AdversarialBco.Poly.Layer2 (kTh kTh_good)
open AdversarialBco.Bit.Asm (deltaBL)
open AdversarialBco.RealRAM (polytope)
open AdversarialBco.BitRAM (toE)
open AdversarialBco.Bit.Cpl (apAdv advOK advPick)
open Matrix

variable {d : ℕ}

/-! ## E14: the Hausdorff gap of a region, packaged -/

/-- The gap for the region `{y ∈ K_ε : Φ°(y) ≤ L}` of P°'s convex quadratic `Φ°`, the anchor
`y₀` at depth `2` and BL's region `Q'`, which holds every point of the shrunk rows where `Φ° ≤ L - D`: every point
of P°'s region is within `h` of `Q'`, and a ball of P°'s region gives one of half its radius times `κ` in `Q'`. -/
theorem gap_pack {d : ℕ} (Ke Ke' Q' : Set (Fin d → ℝ)) (P : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (k : ℝ)
    (hP : Pᵀ = P) (hpsd : ∀ v, 0 ≤ v ⬝ᵥ (P *ᵥ v)) (R κ L D E1 GR h : ℝ) (y0 : Fin d → ℝ)
    (hKe : Convex ℝ Ke) (hR : ∀ y ∈ Ke, oNorm y ≤ R) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hK' : ∀ y ∈ Ke, κ • y ∈ Ke') (hgrad : ∀ z, oNorm z ≤ R → oNorm (P *ᵥ z - b) ≤ GR)
    (hy0 : y0 ∈ Ke) (hΦ0 : df2Phi P b k y0 ≤ L - 2) (hD : 0 ≤ D) (hE1 : E1 = GR * R * (1 - κ))
    (hh : 2 * R * ((D + E1) / 2) + (1 - κ) * R ≤ h) (hhR : h ≤ R) (hR1 : 0 < R)
    (hQ' : ∀ y ∈ Ke', df2Phi P b k y ≤ L - D → y ∈ Q') :
    (∀ y ∈ Ke, df2Phi P b k y ≤ L → ∃ y' ∈ Q', oNorm (y - y') ≤ h) ∧
      ∀ (c : Fin d → ℝ) (r : ℝ), 0 ≤ r → oBall c r ⊆ {y | y ∈ Ke ∧ df2Phi P b k y ≤ L} →
        ∃ c' : Fin d → ℝ, oBall c' (κ * r / 2) ⊆ Q' := by
  have hGR : 0 ≤ GR := by
    have := hgrad 0 (by rw [oNorm_eq]; simp; exact hR1.le)
    exact (oNorm_nonneg _).trans this
  have hE10 : 0 ≤ E1 := by rw [hE1]; have : 0 ≤ 1 - κ := by linarith
                           positivity
  set σ := (D + E1) / 2 with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hσ1 : σ ≤ 1 / 2 := by
    have h1 : 0 ≤ (1 - κ) * R := mul_nonneg (by linarith) hR1.le
    have h2 : 2 * R * σ ≤ R := by linarith
    nlinarith
  have hconv := phi_convexOn P hP hpsd b k Ke hKe
  have hmap := gap_map Ke Ke' Q' (df2Phi P b k) R κ σ L 2 D E1 y0 hKe hR hκ0.le hκ1 hσ0 (by linarith) hK' hconv hy0
    hΦ0 (fun y hy => by rw [hE1]; exact phi_scale P hP hpsd b k R GR κ y hgrad (hR y hy) hκ0.le hκ1) (by
      rw [hσ]; linarith) hQ'
  refine ⟨fun y hy hyL => ⟨_, (hmap y hy hyL).1, (hmap y hy hyL).2.trans hh⟩, fun c r hr hb => ?_⟩
  refine ⟨κ • ((1 - σ) • c + σ • y0), fun x hx => ?_⟩
  refine gap_ball {y | y ∈ Ke ∧ df2Phi P b k y ≤ L} Q' κ σ r c y0 hκ0 (by linarith) hr
    (fun y hy => (hmap y hy.1 hy.2).1) hb ?_
  have hx' : oNorm (x - κ • ((1 - σ) • c + σ • y0)) ≤ κ * r / 2 := hx
  show oNorm (x - κ • ((1 - σ) • c + σ • y0)) ≤ κ * (1 - σ) * r
  refine hx'.trans ?_
  have : 0 ≤ κ * r := mul_nonneg hκ0.le hr
  nlinarith

/-! ## BL's regions at a level against P°'s -/

theorem LT_cast (P : Par) : ((LT P : ℚ) : ℝ) = 799 / 100 * (P.rho : ℝ) - (P.eHat : ℝ) := by
  unfold LT; push_cast; ring

theorem Lmu_cast (P : Par) : ((Lmu P : ℚ) : ℝ) = 8 * (P.rho : ℝ) - (P.eHat : ℝ) := by
  unfold Lmu; push_cast; ring

/-! ## P°'s test statistic: the quadratic of SEL, its Lipschitz bound, the acceptance test -/

theorem refTest_F (c : Df2Ctx d) (π : Df2Path d) (s : ℕ) (y : Fin d → ℝ) :
    (refTest c.p (c.st π s) (π.xi s) (c.Y π s)).1 + (refTest c.p (c.st π s) (π.xi s) (c.Y π s)).2.1 ⬝ᵥ y -
      y ⬝ᵥ ((refTest c.p (c.st π s) (π.xi s) (c.Y π s)).2.2 *ᵥ y) = c.Xi π s y := by
  show (c.p.eta * c.ln π s - 2 * c.kn π s) + ((2 : ℕ) • c.bn π s - c.p.eta • c.Gn π s) ⬝ᵥ y -
    y ⬝ᵥ (c.Pn π s *ᵥ y) = _
  unfold Df2Ctx.Xi Df2Ctx.PhiN df2Phi
  simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, two_nsmul, smul_eq_mul]
  ring

theorem refTest_h (c : Df2Ctx d) (π : Df2Path d) (s : ℕ) :
    (refTest c.p (c.st π s) (π.xi s) (c.Y π s)).2.1 = (2 : ℝ) • (c.bn π s - (c.p.eta / 2) • c.Gn π s) := by
  show (2 : ℕ) • c.bn π s - c.p.eta • c.Gn π s = _
  ext i; simp only [two_nsmul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem refTest_P (c : Df2Ctx d) (π : Df2Path d) (s : ℕ) :
    (refTest c.p (c.st π s) (π.xi s) (c.Y π s)).2.2 = c.Pn π s := rfl

/-! ## E15: the selection lemma at BL's test point, and P°'s test call -/

theorem aT_arith (x r Ne de dd : ℝ) (hx : 0 ≤ x) (hxr : x ≤ r) (hNe : Ne = 1 / de) (hde : 0 < de) (hd : 0 < dd) :
    2 * (x ^ 2 / (Ne * dd * 8)) ≤ de / dd * r ^ 2 / 4 := by
  rw [hNe]
  have h1 : x ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hx hxr 2
  have e : 2 * (x ^ 2 / (1 / de * dd * 8)) = de / dd * x ^ 2 / 4 := by field_simp; ring
  rw [e]
  have : 0 ≤ de / dd := by positivity
  have := mul_le_mul_of_nonneg_left h1 this
  linarith

/-- P°'s test point from BL's: the selection of the selection lemma for P°'s statistic of round `s`. -/
noncomputable abbrev selV (c : Df2Ctx d) (π : Df2Path d) (s : ℕ) (p : Fin d → ℝ) (fire : Bool) : Fin d → ℝ :=
  selT (refTest c.p (c.st π s) (π.xi s) (c.Y π s)).1 (refTest c.p (c.st π s) (π.xi s) (c.Y π s)).2.1
    (refTest c.p (c.st π s) (π.xi s) (c.Y π s)).2.2 (-(c.p.theta * c.p.rho)) (c.st π s).ctr (c.st π s).r p fire

end AdversarialBco.Bit.BLP.RC
