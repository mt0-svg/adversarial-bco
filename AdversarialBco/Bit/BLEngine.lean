/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Bit.BLRun
public import AdversarialBco.Bit.BLBasic
public import AdversarialBco.Bit.CoinSchedLaw
public import AdversarialBco.Bit.ShadowIface
public import AdversarialBco.Poly.Df2WorldDetProof
public import AdversarialBco.Poly.Df2EvAdMeas
public import AdversarialBco.Poly.Df2EvGProof
public import AdversarialBco.Poly.Df2EvYProof
public import AdversarialBco.Poly.Df2SIFactsProof
public import AdversarialBco.Poly.Df2EvSILQ
public import AdversarialBco.Poly.Df2EvSISDF
public import AdversarialBco.Poly.Df2EvSIDQ
public import AdversarialBco.Poly.Poly32OTop
public import AdversarialBco.Bit.ShadowHor
public import AdversarialBco.Bit.ShadowFarm
public import AdversarialBco.StatementConj1
public import AdversarialBco.Poly.Df2Run
public import AdversarialBco.Poly.MachLang
public import AdversarialBco.Bit.BLEngLeaves

@[expose] public section

/-!
# Step 1 of SHADOW for BL's record: `EngineHyp`

The induction `IND(t)` on the good events `Case ∩ Ω_ref ∩ E_bits ∩ Z_n`, over P°'s run:

* `Run.vmode`: from a fresh mode before round `a`, P°'s mode before round `a + s` is the mode of the virtual epoch
  started before `a` (on `Case`);
* `Run.detHyp_of_good`: the five events of the virtual epoch started at `a < n` at the horizon `n - a` give DET's
  hypotheses there;
* `ind`: before every round `t ≤ n` with no decoupled round before it, both learners are in mode `run` on one virtual
  epoch of P° started at a fresh mode, the epoch continued through its rounds `< t - a`, with `Track` between BL's and
  P°'s states (pieces C, `RoundC`, at each step, and Lemma HOR (c), `hor_step`);
* `engine_of`: the shift clause (piece C `PlayC`, Lemma MPAR, Lemma TV with `κ1 = 0` on `Z_n`) and the regret clause
  (E17 with (P4)).
-/

open scoped Matrix

namespace AdversarialBco.Bit.Cpl

open AdversarialBco.RealRAM AdversarialBco.Poly AdversarialBco.Poly.Layer2
open AdversarialBco.Poly.Conj1 (fL)

variable {d : ℕ}

/-- An epoch continued through its rounds `< s` is in mode `run` at its state before round `s`. -/
theorem mode_run_of_cont (c : Df2Ctx d) (π : Df2Path d) :
    ∀ s, (∀ u < s, c.cont π u) → c.mode π s = .run (c.st π s)
  | 0, _ => rfl
  | s + 1, h => by
    obtain ⟨st, hst, -⟩ := h s (Nat.lt_succ_self s)
    simp only [Df2Ctx.st, hst, Df2Mode.stOr]

end AdversarialBco.Bit.Cpl

