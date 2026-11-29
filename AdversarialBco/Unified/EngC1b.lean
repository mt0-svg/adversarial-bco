/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Unified.EngC1a

@[expose] public section

/-!
# Piece C for BL-O, part C1 (b): Lemma TRACK at `s + 1` and the fields

Bit/BLRoundC1.lean (second half) for BL-O at `k`: E4 and Lemma TRACK for `A'` and `B'` at `s + 1`, the guard R10,
E7 and E8 (`u`, `w`, `P`), E9 and E11 (the fields `b, k, G, l`), and `c1O : C1O`. Nothing here reads the gauge, the
oracle or the reading beyond `eY` of part (a).
-/

namespace AdversarialBco.Unified.Eng.RCHypO

open AdversarialBco AdversarialBco.Poly
open AdversarialBco.Poly.LeanAp (oNorm_eq oNorm_add_le oNorm_sub_le oNorm_smul abs_dot_le oNorm_sq oNorm_nonneg
  oNorm_neg oNorm_sub_comm)
open AdversarialBco.Unified.BLO AdversarialBco.Unified.Eng AdversarialBco.Unified.EngC
open AdversarialBco.Unified.BudK (poK parK)
open AdversarialBco.Bit.BLP (Par St Mode init rnd sqrtDn rndM rndV frob2 cV cM opN)
open AdversarialBco.Bit.BLP.RC
open AdversarialBco.BitRAM (toE)
open Matrix

variable {d : ℕ} {K : Set (E d)} {orc : (Fin d → ℚ) → ℕ → Bool} {c : CfgO d} {k : ℕ}
  {ap : ℕ → ApFun d} {π : Df2Path d} {s : ℕ} {st : St d} {ξ' : Fin d → ℚ} {ζ' : ℚ} {Z ε : ℝ} {f : E d → ℝ}

/-! ## Lemma TRACK at `s + 1` -/

theorem frob2_cast (M : Matrix (Fin d) (Fin d) ℚ) : ((frob2 M : ℚ) : ℝ) = ∑ i, ∑ j, (cM M i j) ^ 2 := by
  simp [frob2, cM]





end AdversarialBco.Unified.Eng.RCHypO

