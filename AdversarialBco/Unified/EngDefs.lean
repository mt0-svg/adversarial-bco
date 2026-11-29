/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Unified.AsmMain
public import AdversarialBco.Unified.BudA
public import AdversarialBco.Bit.BLRoundIface
public import AdversarialBco.Unified.BLOParam

@[expose] public section

/-!
# Step 1 of SHADOW for BL-O's record: the pieces of the engine hypothesis

Step 1 of SHADOW (the tracking of the two learners, piece C and its cut C1 / C2) for BL-O at a free `k`
(`k = kDel δ` in the run), with the constants of Theorem BUD at `k` (Unified/BudDefs.lean). The pieces:

* `TrackK`: the tracking of BL-O's state against P°'s with the bounds of BUD at `k`.
* Piece C, on one round of an abstract configuration `c` (no record): `RCHypO` (the hypotheses of piece C for
  BL-O: the frame of the oracle in place of the rows, the case `PgGood` at P°'s radius, the noisy coupled
  observation `Y° = pt'(f(x') + ε + Z/2)/2 + 2(pt' - 1)/ε'` with `|ε|` within the no-clip bound); `C1O` (R5 to R10,
  `C1OutK`), `C2O` (the test call, the fire, line μ, with `apO` and ELL-O's contract `apSpecO`), `RoundCO`
  (`roundCO_of : C1O → C2O → RoundCO`); `PlayCO` (`|X' - X°| ≤ X̄`, reads neither the loss nor the gauge).
* On the record `recO`: `EngInvO` (`IND(t)` of Proposition SHADOW) and `RoundBndO` (the shift and the regret of a round
  in `IND(t)`: `0 < r`, `tvB ≤ κ + κ |ε_t|` with `κ = kapO`, and the loss gap `regO/n`).

`RoundBndO` follows from `PlayCO`, `GaugeBandO` and Lemma SHIFT with the noise (`tau_shift`, Unified/BLOParam.lean).
-/

open MeasureTheory

namespace AdversarialBco.Unified.Eng

open AdversarialBco AdversarialBco.Poly AdversarialBco.Poly.Layer2 AdversarialBco.Bit.Cpl
open AdversarialBco.Unified.World AdversarialBco.Unified.BLO AdversarialBco.Unified.Asm
open AdversarialBco.Unified.BudK (poK parK)
open AdversarialBco.Bit.BLP (Par St Mode init rnd sqrtDn rndM rndV frob2 cV cM opN)
open AdversarialBco.BitRAM (toE)
open AdversarialBco.BitRAMO (clip)
open Matrix

variable {d : ℕ}

/-! ## Piece C: one round of a configuration -/

/-- BL-O's play of a round in mode `run st`. -/
noncomputable abbrev xO (orc : (Fin d → ℚ) → ℕ → Bool) (c : CfgO d) (st : St d) (ξ' : Fin d → ℚ) : E d :=
  toE (playPtO orc c (.run st) ξ')

/-- BL-O's reading of a round in mode `run st` with the loss `f` and the noise `ε`: `clip q ⌊2^p (f(x') + ε)⌋`. -/
noncomputable def obsO (orc : (Fin d → ℚ) → ℕ → Bool) (c : CfgO d) (st : St d) (ξ' : Fin d → ℚ) (f : E d → ℝ)
    (ε : ℝ) : ℤ :=
  clip c.qO ⌊(2 : ℝ) ^ c.par.p * (f (xO orc c st ξ') + ε)⌋

/-- BL-O's values of R5 YOBS to R9 INCR in mode `run` (`rv` of Bit/BLRoundIface.lean with the gauge play `ptO`; the
`let`s of `stepO`). -/
def rvO (orc : (Fin d → ℚ) → ℕ → Bool) (c : CfgO d) (st : St d) (ξ : Fin d → ℚ) (ζ : ℚ) (obs : ℤ) :
    Bit.BLP.RC.RV d :=
  let P := c.par
  let w := st.A *ᵥ ξ
  let X := XO c st ξ
  let pt := ptO orc c X
  let Y := rnd P.p (pt * ((obs : ℚ) / 2 ^ P.p + ζ) / 2 + 2 * (pt - 1) / P.eps)
  let cc := P.kapc * Y
  let a := 1 - cc
  let q := a + cc * (ξ ⬝ᵥ ξ)
  let s1 := sqrtDn P.p (1 / a)
  let s3 := sqrtDn P.p a
  let rq := sqrtDn P.p q
  let s2 := rnd P.p (cc / (s3 * rq * (s3 + rq)))
  let s4 := rnd P.p (cc / (s3 + rq))
  let A' := rndM P.p (s1 • st.A - s2 • vecMulVec w ξ)
  let B' := rndM P.p (s3 • st.B + s4 • vecMulVec (st.B *ᵥ ξ) ξ)
  let u := st.B *ᵥ ξ
  let v := st.Bᵀ *ᵥ st.mu
  let b' := st.b + rndV P.p (cc • ((u ⬝ᵥ st.mu) • u - st.B *ᵥ v))
  let k' := st.k + rnd P.p (cc / 2 * ((u ⬝ᵥ st.mu) ^ 2 - v ⬝ᵥ v))
  let g := rndV P.p ((Y * P.nu) • u)
  let G' := st.G + g
  let l' := st.l + rnd P.p (g ⬝ᵥ st.mu)
  ⟨Y, cc, a, q, s1, s3, rq, s2, s4, A', B', b', k', g, G', l'⟩

end AdversarialBco.Unified.Eng
