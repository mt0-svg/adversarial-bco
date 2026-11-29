/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Unified.EngC2b

@[expose] public section

/-!
# Piece C for BL-O, part C2 (c): E13, Lemma SEL and P°'s test call

Bit/BLRoundC2.lean (E13, E15) for BL-O at `k`: BL-O's test statistic `Xi'` against P°'s `Xi°` on `B_R`, Lemma SEL at
BL-O's test point (its call through `apSpecO` on `regO`), and P°'s test call under the advice `advC` (the checked
routine accepts `selV(p', β)` at `e_T = 1`).
-/

namespace AdversarialBco.Unified.EngC

open AdversarialBco AdversarialBco.Poly
open AdversarialBco.Unified.BLO AdversarialBco.Unified.Eng AdversarialBco.Unified.Asm
open AdversarialBco.Bit.BLP (Par St Mode init rnd sqrtDn rndM rndV frob2 cV cM opN LT Lmu rB eBL CallQ)
open AdversarialBco.Bit.BLP.RC
open Matrix

variable {d : ℕ}

/-! ## E13: BL's test statistic against P°'s -/

/-- BL's test statistic `Xi'(y) = η'(l' - G'·y) - 2 Φ'(y)` read in `ℝ`. -/
noncomputable def xiBO (c : CfgO d) (r : RV d) (y : Fin d → ℝ) : ℝ :=
  (c.par.eta : ℝ) * ((r.l : ℝ) - cV r.G ⬝ᵥ y) - 2 * df2Phi (cM r.B * (cM r.B)ᵀ) (cV r.b) r.k y

theorem fireO_iff (c : CfgO d) (r : RV d) (p : Fin d → ℚ) :
    fireO c r p ↔ xiBO c r (cV p) ≤ -(c.par.rho : ℝ) + c.par.eHat := by
  unfold fireO
  rw [← Rat.cast_le (K := ℝ)]
  have e : (((c.par.eta * (r.l - r.G ⬝ᵥ p) - 2 * (p ⬝ᵥ ((r.B * r.Bᵀ) *ᵥ p) / 2 - r.b ⬝ᵥ p + r.k)) : ℚ) : ℝ) =
      xiBO c r (cV p) := by
    unfold xiBO df2Phi
    push_cast
    simp only [cV_dot, cM_mulVec, cM_mul, cM_transpose]
    ring
  rw [e]; push_cast; rfl

/-- The objective of BL's test call, `yᵀP'_+y/2 - w'_+·y`. -/
theorem obj_T (c : CfgO d) (st : St d) (r : RV d) (y : Fin d → ℝ) :
    (callTO c st r).obj y = y ⬝ᵥ ((cM r.B * (cM r.B)ᵀ) *ᵥ y) / 2 -
      (cV r.b - ((c.par.eta : ℝ) / 2) • cV r.G) ⬝ᵥ y := by
  have e : ∀ D : CallQ d, D.P = r.B * r.Bᵀ → D.f = r.b - (c.par.eta / 2) • r.G →
      D.obj y = y ⬝ᵥ ((cM r.B * (cM r.B)ᵀ) *ᵥ y) / 2 - (cV r.b - ((c.par.eta : ℝ) / 2) • cV r.G) ⬝ᵥ y := by
    intro D hP hf
    unfold CallQ.obj
    rw [hP, hf]
    change y ⬝ᵥ (cM (r.B * r.Bᵀ) *ᵥ y) / 2 - cV (r.b - (c.par.eta / 2) • r.G) ⬝ᵥ y = _
    rw [cM_mul, cM_transpose, cV_sub, cV_smul]
    push_cast; rfl
  unfold callTO; split <;> exact e _ rfl rfl

/-- `Xi'(y) = η' l' - 2 k' - 2 obj(y)` (Lemma SEL, the expansion of BL's statistic). -/
theorem xiB_obj (c : CfgO d) (st : St d) (r : RV d) (y : Fin d → ℝ) :
    xiBO c r y = (c.par.eta : ℝ) * r.l - 2 * r.k - 2 * (callTO c st r).obj y := by
  rw [obj_T]
  unfold xiBO df2Phi
  simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  ring
end AdversarialBco.Unified.EngC

