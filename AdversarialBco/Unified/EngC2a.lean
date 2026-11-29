/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Unified.EngC1b
public import AdversarialBco.Bit.BLRoundC2

@[expose] public section

/-!
# Piece C for BL-O, part C2 (a): BL-O's calls, its regions against `K_ε`, E12

Bit/BLRoundC2.lean (first part) for BL-O at `k`. BL-O's test call and call of line μ (`callTO`, `callMO`, verbatim
from `stepO`) have no rows: the region of a call is `regO K c D = QKs K c (1 - ε')⁻¹ ∩ regionC D`, the K-part
`{y | μ_S + A_S y/(1 - ε') ∈ K}` read by ELL-O through the CM test (`apSpecO`). Against P°'s `K_ε = (1 - ε) K~`
(`K~ = S(K)` on `PgGood`, `Kt_eq`): `QKs (1 - ε')⁻¹ ⊆ K_ε` (`keps_of_QK`, `ε ≤ ε'` and `S(K)` convex with `0`) and
`κ K_ε ⊆ QKs (1 - ε')⁻¹`, `κ = (1 - ε')/(1 - ε)` (`QK_of_keps`), in place of v2.1's rows at the level `1 - ε'`.
-/

namespace AdversarialBco.Unified.EngC

open AdversarialBco AdversarialBco.Poly
open AdversarialBco.Poly.LeanAp (oNorm_eq oNorm_add_le oNorm_sub_le oNorm_smul abs_dot_le oNorm_sq oNorm_nonneg
  oNorm_neg oNorm_sub_comm)
open AdversarialBco.Unified.BLO AdversarialBco.Unified.Eng AdversarialBco.Unified.Asm
open AdversarialBco.Unified.BudK (poK parK)
open AdversarialBco.Bit.BLP (Par St Mode init rnd sqrtDn rndM rndV frob2 cV cM opN LT Lmu rB eBL CallQ)
open AdversarialBco.Bit.BLP.RC
open AdversarialBco.BitRAM (toE)
open Matrix

variable {d : ℕ}

/-! ## BL-O's round after R10 -/

/-- BL-O's test call (R11) from the values `r` of R5 to R9. -/
def callTO (c : CfgO d) (st : St d) (r : RV d) : CallQ d :=
  if st.first then callO c 0 0 0 (1 - c.par.eps) (r.B * r.Bᵀ) (r.b - (c.par.eta / 2) • r.G)
      ((1 - c.par.eps) ^ 2 / (c.par.Ne * d * 8))
  else callO c (st.B * st.Bᵀ) st.b (LT c.par - st.k) (rB c.par / 2) (r.B * r.Bᵀ)
      (r.b - (c.par.eta / 2) • r.G) (rB c.par ^ 2 / (c.par.Ne * d * 8))

/-- BL-O's fire test (R12) at the test point `p`. -/
abbrev fireO (c : CfgO d) (r : RV d) (p : Fin d → ℚ) : Prop :=
  c.par.eta * (r.l - r.G ⬝ᵥ p) - 2 * (p ⬝ᵥ ((r.B * r.Bᵀ) *ᵥ p) / 2 - r.b ⬝ᵥ p + r.k) ≤ -c.par.rho + c.par.eHat

/-- BL-O's Newton point of line μ (R13). -/
def wmuO (c : CfgO d) (st : St d) (ξ : Fin d → ℚ) (r : RV d) : Fin d → ℚ :=
  st.mu - rnd c.par.p (c.par.eta * r.Y * c.par.nu / r.q) • (st.A *ᵥ ξ)

/-- BL-O's call of line μ (R14). -/
def callMO (c : CfgO d) (n : ℕ) (st : St d) (ξ : Fin d → ℚ) (r : RV d) : CallQ d :=
  callO c (r.B * r.Bᵀ) r.b (Lmu c.par - r.k) (rB c.par / 2) (r.B * r.Bᵀ) ((r.B * r.Bᵀ) *ᵥ wmuO c st ξ r)
    (eBL c.par d n)

/-- BL-O's region of a call: the K-part at the scale `(1 - ε')⁻¹` and the region of the call (`ApSpecO`). -/
def regO (K : Set (E d)) (c : CfgO d) (D : CallQ d) : Set (Fin d → ℝ) :=
  QKs K c (1 - c.par.eps)⁻¹ ∩ regionC D

/-! ## BL-O's regions -/

/-- The region of a call built by `callO`, read in `ℝ^d`. -/
theorem regO_callO (K : Set (E d)) (c : CfgO d) (H : Matrix (Fin d) (Fin d) ℚ) (g : Fin d → ℚ) (ℓ r : ℚ)
    (P : Matrix (Fin d) (Fin d) ℚ) (f : Fin d → ℚ) (e : ℚ) (y : Fin d → ℝ) :
    y ∈ regO K c (callO c H g ℓ r P f e) ↔
      y ∈ QKs K c (1 - c.par.eps)⁻¹ ∧ df2Phi (cM H) (cV g) 0 y ≤ ℓ ∧ oNorm y ≤ c.par.Rint := by
  have e1 : y ⬝ᵥ (H.map ((↑) : ℚ → ℝ) *ᵥ y) / 2 - (fun j => (g j : ℝ)) ⬝ᵥ y = df2Phi (cM H) (cV g) 0 y := by
    unfold df2Phi cM cV; ring
  show y ∈ QKs K c (1 - c.par.eps)⁻¹ ∧
      (y ⬝ᵥ (H.map ((↑) : ℚ → ℝ) *ᵥ y) / 2 - (fun j => (g j : ℝ)) ⬝ᵥ y ≤ (ℓ : ℝ) ∧
        oNorm y ≤ (((c.par.Rint : ℕ) : ℚ) : ℝ)) ↔ _
  rw [e1, Rat.cast_natCast]

/-- The region of a call of BL-O at the level `ℓ₀` for its quadratic `(H, g, k)`. -/
theorem regO_callO_k (K : Set (E d)) (c : CfgO d) (Hq : Matrix (Fin d) (Fin d) ℚ) (g : Fin d → ℚ) (ℓ0 kq r : ℚ)
    (P : Matrix (Fin d) (Fin d) ℚ) (f : Fin d → ℚ) (e : ℚ) (y : Fin d → ℝ) :
    y ∈ regO K c (callO c Hq g (ℓ0 - kq) r P f e) ↔
      y ∈ QKs K c (1 - c.par.eps)⁻¹ ∧ df2Phi (cM Hq) (cV g) kq y ≤ ℓ0 ∧ oNorm y ≤ c.par.Rint := by
  rw [regO_callO]
  unfold df2Phi
  push_cast
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, h3⟩

end AdversarialBco.Unified.EngC

namespace AdversarialBco.Unified.Eng.RCHypO

open AdversarialBco AdversarialBco.Poly
open AdversarialBco.Poly.LeanAp (oNorm_eq oNorm_add_le oNorm_sub_le oNorm_smul abs_dot_le oNorm_sq oNorm_nonneg
  oNorm_neg oNorm_sub_comm)
open AdversarialBco.Poly.Layer2 (kTh kTh_good)
open AdversarialBco.Unified.BLO AdversarialBco.Unified.Eng AdversarialBco.Unified.EngC AdversarialBco.Unified.Asm
open AdversarialBco.Unified.BudK (poK parK)
open AdversarialBco.Bit.BLP (Par St Mode init rnd sqrtDn rndM rndV frob2 cV cM opN LT Lmu rB eBL CallQ)
open AdversarialBco.Bit.BLP.RC
open AdversarialBco.BitRAM (toE)
open Matrix

variable {d : ℕ} {K : Set (E d)} {orc : (Fin d → ℚ) → ℕ → Bool} {c : CfgO d} {k : ℕ}
  {ap : ℕ → ApFun d} {π : Df2Path d} {s : ℕ} {st : St d} {ξ' : Fin d → ℚ} {ζ' : ℚ} {Z ε : ℝ} {f : E d → ℝ}

/-! ## BL-O's regions against `K_ε` -/

theorem cast_inv_eps (c : CfgO d) : (((1 - c.par.eps)⁻¹ : ℚ) : ℝ) = (1 - ((c.par.eps : ℚ) : ℝ))⁻¹ := by
  push_cast; ring

end AdversarialBco.Unified.Eng.RCHypO
