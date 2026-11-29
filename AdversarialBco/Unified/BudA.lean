/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Unified.BudEnc
public import AdversarialBco.Unified.BudEncMaj
public import Mathlib
public import AdversarialBco.Bit.TriSamp

@[expose] public section

/-!
# Theorem BUD of BL-O at `k`

Lemma ENC and Theorem BUD at every `(d, n, k)` of the case `RunCaseK`, after Bit/PieceA/BudA.lean: `encOKK` reads the
fields of `EncOK` off `EncR.OK (encR d n k)` (Unified/BudEnc.lean, BudEncMaj.lean), `budAK` the fields of `BudOK` off
`Reg.OK (regK d n k)` (Unified/BudInst.lean, BudMaj.lean, BudMajO.lean), with `log(14n/δe) ≤ Lgb` and the coin bound
proved here. The budgets in `δ` use `2^k ≤ N_e(k)`.

At the input `δ`: `budO` gives `BudOK d n (kDel δ)` under `RunCaseO`-form hypotheses, and `R(po) ≤ R'` (`EncOK.R_le`)
with `36.4 d λ(ρ_h) ≤ R(po)` (from Bit/TriSamp.lean) for the position.
-/

namespace AdversarialBco.Unified.BudK

open AdversarialBco AdversarialBco.Poly AdversarialBco.Unified.BLO
open AdversarialBco.Unified.BudR (EncR)

theorem coins_leK (d n k : ℕ) :
    (n : ℝ) * (((d + 1) / 2 + 1 : ℕ) : ℝ) * (1 / 2 ^ ((parK d n k).B / 2) : ℝ) ≤ dbits d n k := by
  have ht := t2_tpK d n k
  have hc : (((d + 1) / 2 + 1 : ℕ) : ℝ) ≤ (d : ℝ) + 2 := by
    have : (d + 1) / 2 + 1 ≤ d + 2 := by omega
    exact_mod_cast this
  have hB : (0 : ℝ) < 2 ^ ((parK d n k).B / 2) := by positivity
  show _ ≤ tp d n k / 4
  rw [mul_one_div, div_le_div_iff₀ hB (by norm_num)]
  have hn0 : (0 : ℝ) ≤ n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hc hn0]

/-- `2^k ≤ N_e(k)`. -/
theorem two_pow_le_Ne (d n k : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) : (2 : ℝ) ^ k ≤ Ne d n k := by
  show (2 : ℝ) ^ k ≤ ((NeO d n k : ℕ) : ℝ)
  have : 2 ^ k ≤ NeO d n k := by
    unfold NeO
    have h1 : 1 ≤ d ^ 3 := Nat.one_le_pow _ _ hd
    have h2 : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ hn
    calc 2 ^ k ≤ 2 ^ (17 + k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 1 * 2 ^ (17 + k) * 1 * 1 := by ring
      _ ≤ 15 * 2 ^ (17 + k) * d ^ 3 * n ^ 4 := by gcongr; norm_num
  exact_mod_cast this

end AdversarialBco.Unified.BudK
