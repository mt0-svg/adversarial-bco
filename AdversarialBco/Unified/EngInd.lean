/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Unified.EngRec

@[expose] public section

/-!
# Step 1 of SHADOW for BL-O's record: the induction `IND(t)`

The facts of Bit/BLEngine.lean for BL-O's record `recO` (Unified/AsmRec.lean) at `k = k_δ`:

* the epoch start: `ε ≤ ε' ≤ 1/2` (`eps_factsK`, Theorem BUD at `k`), and `0 < ε < 1` at P°'s parameters in the case
  `ε ≤ 1/4` (`eps01`, with `deltaO_lt_one`);
* the frame of BL-O's configuration on an input of `TheoremUnified` (`frameW`), and a good position of `PgGood` as a
  good position of BL-O's configuration (`goodPos_of_pg`);
* the round: the algebra `y_alg'` of the coupled observation with the shift `(m, r)` named.
-/

open MeasureTheory

namespace AdversarialBco.Unified.Eng

open AdversarialBco AdversarialBco.Poly AdversarialBco.Poly.Layer2 AdversarialBco.Bit.Cpl
open AdversarialBco.Unified.World AdversarialBco.Unified.BLO AdversarialBco.Unified.Asm
open AdversarialBco.Unified.BudK (poK parK)
open AdversarialBco.Bit.BLP (Par St Mode init refX refPt cV cM opN)
open AdversarialBco.BitRAM (toE)
open AdversarialBco.Poly.Conj1 (fL)
open Matrix

variable {d : ℕ}

/-! ## The epoch start -/

/-- A good position of `PgGood` is a good position of BL-O's configuration. -/
theorem goodPos_of_pg {K : Set (E d)} {c : CfgO d} {R : ℝ} (h : PgGood d K R (some c.S)) : GoodPos K c R := by
  obtain ⟨P, hP, -, h1, h2, -⟩ := h
  obtain rfl := Option.some_inj.1 hP
  exact ⟨h1, h2⟩

/-! ## The round -/

/-- The algebra of the coupled observation with the shift `(m, r)` named. -/
theorem y_alg' {pto pt' F0 F1 nz Z e e' m r : ℝ} (hp : pto ≠ 0) (hr : r = pt' / pto)
    (hm : m = (pt' / pto - 1) * nz + (pt' * F1 - pto * F0 + 4 * (pt' - 1) / e' - 4 * (pto - 1) / e) / pto) :
    pto * (F0 / 2 + (nz + (m + r * Z / 2)) / 2) + 2 * (pto - 1) / e =
      pt' * (F1 + nz + Z / 2) / 2 + 2 * (pt' - 1) / e' := by
  subst hr hm
  field_simp
  ring

section Rec

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : Set (E d)} {coin : Ω → ℕ → Bool}
  {loss : ℕ → Ω → E d → ℝ} {noise : ℕ → Ω → ℝ} {n : ℕ} {δ r0 R0 : ℚ} {a : Fin d → ℚ}
  {orc : (Fin d → ℚ) → ℕ → Bool}

set_option hygiene false in
local notation "BB" => recO n δ r0 R0 a orc h hI.convex
set_option hygiene false in
local notation "WE" => extO n δ r0 R0 a h
set_option hygiene false in
local notation "WW" => envWorld orc coin loss noise ω.1
set_option hygiene false in
local notation "CC" => cfgW d n δ r0 R0 a (envWorld orc coin loss noise ω.1)
set_option hygiene false in
local notation "DB" => dBL d n δ

end Rec

end AdversarialBco.Unified.Eng
