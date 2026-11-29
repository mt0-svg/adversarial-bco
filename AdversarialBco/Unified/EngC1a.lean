/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Unified.EngPlay
public import AdversarialBco.Unified.BLOGeom
public import AdversarialBco.Bit.BLRoundC1

@[expose] public section

/-!
# Piece C for BL-O, part C1 (a): the observation and the factor

Bit/BLRoundC1.lean (first half) for BL-O at `k`: BL-O's values of R5 to R9 (`rvO`, the `let`s of `stepO`), E2 (the
observation) and E3 (the factor) with E16's `Δ_q` and the guard R7, against P°'s update of round `s`. Two changes
against v2.1:

* `pt_le` (`1 ≤ pt' ≤ P̄`): the gauge play `ptO` is within `1 + 2^{-p-2}` of the gauge of `S(K)` (`gaugeBandO`, in
  the good position at P°'s radius), and `S(K) = K~` is P°'s body on `PgGood`;
* `eY` (`|Y' - Y°| ≤ e_Y`): the reading is `clip q ⌊2^p (f(x') + ε)⌋`; the play is in `K` (`play_int`, the cross
  check passes by `crossOKO`), so `f(x') ∈ [0, 1]`, and `|f(x') + ε|` is within the no-clip bound, so the clip does
  not act and the reading is within `2^{-p}` (`obsClipO`).
-/

namespace AdversarialBco.Unified.EngC

open AdversarialBco AdversarialBco.Poly
open AdversarialBco.Poly.LeanAp (oNorm_eq oNorm_add_le oNorm_sub_le oNorm_smul abs_dot_le oNorm_sq oNorm_nonneg
  oNorm_neg oNorm_sub_comm)
open AdversarialBco.Unified.BLO AdversarialBco.Unified.Eng
open AdversarialBco.Unified.BudK (poK parK)
open AdversarialBco.Bit.BLP (Par St Mode init rnd sqrtDn rndM rndV frob2 cV cM opN)
open AdversarialBco.Bit.BLP.RC
open AdversarialBco.BitRAM (toE)
open Matrix

variable {d : ℕ}

/-! ## BL-O's values, line by line -/

section rv

variable (orc : (Fin d → ℚ) → ℕ → Bool) (c : CfgO d) (st : St d) (ξ : Fin d → ℚ) (ζ : ℚ) (obs : ℤ)

theorem rvO_Y : (rvO orc c st ξ ζ obs).Y = rnd c.par.p (ptO orc c (XO c st ξ) * ((obs : ℚ) / 2 ^ c.par.p + ζ) / 2 +
    2 * (ptO orc c (XO c st ξ) - 1) / c.par.eps) := rfl

end rv

end AdversarialBco.Unified.EngC

/-! ## From `RCHypO` -/

namespace AdversarialBco.Unified.Eng.RCHypO

open AdversarialBco AdversarialBco.Poly
open AdversarialBco.Poly.LeanAp (oNorm_eq oNorm_add_le oNorm_sub_le oNorm_smul abs_dot_le oNorm_sq oNorm_nonneg
  oNorm_neg oNorm_sub_comm)
open AdversarialBco.Poly.Layer2 (kTh kTh_good)
open AdversarialBco.Unified.BLO AdversarialBco.Unified.Eng AdversarialBco.Unified.EngC
open AdversarialBco.Unified.BudK (poK parK)
open AdversarialBco.Bit.BLP (Par St Mode init rnd sqrtDn rndM rndV frob2 cV cM opN)
open AdversarialBco.Bit.BLP.RC
open AdversarialBco.BitRAM (toE)
open AdversarialBco.BitRAMO (clip)
open Matrix

variable {d : ℕ} {K : Set (E d)} {orc : (Fin d → ℚ) → ℕ → Bool} {c : CfgO d} {k : ℕ}
  {ap : ℕ → ApFun d} {π : Df2Path d} {s : ℕ} {st : St d} {ξ' : Fin d → ℚ} {ζ' : ℚ} {Z ε : ℝ} {f : E d → ℝ}

/-! ### E2: the gauge play and the observation -/


/-- P°'s coefficient `φ = c/((a q)^{1/2}(a^{1/2} + q^{1/2}))` and `ψ = c/(a^{1/2} + q^{1/2})` of round `s`. -/
noncomputable def phi (c : Df2Ctx d) (π : Df2Path d) (s : ℕ) : ℝ :=
  c.cc π s / (Real.sqrt (c.aa π s) * Real.sqrt (c.qq π s) * (Real.sqrt (c.aa π s) + Real.sqrt (c.qq π s)))

noncomputable def psi (c : Df2Ctx d) (π : Df2Path d) (s : ℕ) : ℝ :=
  c.cc π s / (Real.sqrt (c.aa π s) + Real.sqrt (c.qq π s))


end AdversarialBco.Unified.Eng.RCHypO
