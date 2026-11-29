/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Unified.EngC2a
public import AdversarialBco.Unified.BLOAp

@[expose] public section

/-!
# Piece C for BL-O, part C2 (b): the gaps E14 and the two calls

E14 and the calls for BL-O at `k`: the Hausdorff gap between P°'s regions `R⁻_s`, `R⁺_s` and
BL-O's regions `regO` of the test call and of line μ, and BL-O's two calls through ELL-O's contract `apSpecO` (in the
good position at P°'s radius, `ε' ≤ 1/2`, on a ball of the region).
-/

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




theorem gram_psd (B : Matrix (Fin d) (Fin d) ℚ) : ((B * Bᵀ).map ((↑) : ℚ → ℝ)).PosSemidef := by
  change (cM (B * Bᵀ)).PosSemidef
  rw [cM_mul, cM_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose _


end AdversarialBco.Unified.Eng.RCHypO
