/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Unified.BLOSpec
public import AdversarialBco.Bit.BLRun

@[expose] public section

/-!
# Theorem BUD of BL-O: the constants at a free `k_δ`

UNI-PLAY, UNI-DELTA, UNI-BUD. BL-O's PARAM `parO d n δ = parN (NeO d n (kDel δ)) d n`, the reference `df2oPar d n δ_BL`,
`δ_BL = deltaO d n (kDel δ)`, read `δ` only through `k = kDel δ`; so every constant here is at a free `k : ℕ`:
`poK d n k = df2oPar d n (deltaO d n k)` and `parK d n k = parN (NeO d n k) d n` (`poO d n δ = poK d n (kDel δ)`,
`parO d n δ = parK d n (kDel δ)` by `rfl`).

The constants of the namespace `Bud` of Bit/BLRun.lean at `(d, n, k)`,
word for word with `po d n` read as `poK d n k` and `par d n` as `parK d n k`; `EncOK` (Lemma ENC) and `BudOK`
(Theorem BUD) with the same fields; and the fields BL-O adds:

* the gauge band of the play (`GaugeBandO`, `η_g = 2^{-p-2}`): `|pt' - pt_{ε'}(X')| ≤ gb = 2^{-p-1} π̄`;
* the shift with the noise (route Sec. 3.6, m5): `|r - 1| + |μ| ≤ S + band`, `S = (2 + 16/ε) X̄ + m_par` (v2.1's
  `(3/4) κ0`), `band = gb (2 + (R π̄ + 4)/ε)`; with `tau_shift` (Unified/BLOParam.lean) the clause of `EngineHypW`
  holds at `κ0 = κ1 = kapO = 2 (S + band)`;
* the regret of a round with the band, `regO`;
* the budgets in `δ`: `2^{-p-2} ≤ 2^{-k}/8`, `n (κ0 + κ1) ≤ 2^{-k}/8`; `2^{-k} < δ` by `DeltaO`.
-/

namespace AdversarialBco.Unified.BudK

open AdversarialBco AdversarialBco.Poly AdversarialBco.Unified.BLO
open AdversarialBco.Bit.BLP (Par)

/-- P°'s parameters at BL-O's confidence `δ_BL = 2^{-19-k}/(d n)³`. -/
noncomputable def poK (d n k : ℕ) : Df2OPar := df2oPar d n (deltaO d n k)

/-- BL-O's PARAM at `k`. -/
def parK (d n k : ℕ) : Par := parN (NeO d n k) d n

theorem parO_eq (d n : ℕ) (δ : ℚ) : parO d n δ = parK d n (kDel δ) := rfl


/-- `N_e = 1/δe`. -/
noncomputable def Ne (d n k : ℕ) : ℝ := (NeO d n k : ℝ)
/-- `Le`. -/
noncomputable def Le (d n k : ℕ) : ℝ := (poK d n k).Le
/-- `u = 2^{-p}`. -/
noncomputable def tp (d n k : ℕ) : ℝ := 1 / 2 ^ (parK d n k).p
/-- `ê = 2^{-p + 3ℓe + 6ℓd + 64}`. -/
noncomputable def eh (d n k : ℕ) : ℝ := ((parK d n k).eHat : ℝ)
/-- `δbits = 2^{-p-2}` (Lemma BITS). -/
noncomputable def dbits (d n k : ℕ) : ℝ := tp d n k / 4

end AdversarialBco.Unified.BudK
