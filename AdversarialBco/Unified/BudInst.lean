/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Unified.BudDefs
public import Mathlib
public import AdversarialBco.Bit.PieceA.Regime

@[expose] public section

/-!
# Theorem BUD of BL-O: the base constants at `k` as a `Reg`

`regK d n k` reads the base constants of Unified/BudDefs.lean at `(d, n, k)`; every derived constant there is the one
of `Reg` (Unified/BudReg.lean) at `regK d n k` by definition. `reg_okK` proves `Reg.OK (regK d n k)` in the case
`RunCaseK d n k`, after Bit/PieceA/Inst.lean:

* the reference at `δ_BL = 2^{-19-k}/(dn)³`: `δ₁ = δ_BL/3`, `δe = 1/N_e(k)`, `Le = 36 ln N_e(k)` and the formulas of
  `λ, η, ε, ρ, κ_c` (`poK_de`, `Le_eq`, ...);
* the regime facts by monotonicity in `N_e`: `N_e(k) = 2^k N_e(0)` (`NeO_cast`), so `Le(k) ≥ Le(0)` and
  `ε(k) ≥ ε(0)`; in the case `ε(0) ≤ 1/4`, and Bit/PieceA/Regime.lean gives `N_e(0) > 2^700`, `Le(0) ≥ 17467`,
  `d^15 ≤ N_e(0)`, `32⁴ n⁴ ≤ N_e(0)`; `n ≥ 29000² d³ Le(k)^10` from `ε(k) ≤ 1/2` (`n_ge_of_eps`), hence
  `(10 Le(k))^40 ≤ N_e(k)`;
* the precision facts generic in `N_e` through its bit length (`gen_u`, `gen_eh`, `t2_tpK`).
-/

namespace AdversarialBco.Unified.BudK

open AdversarialBco AdversarialBco.Poly AdversarialBco.Unified.BLO


/-! ## The precision -/

/-- `ℓe = len N_e(k)`. -/
def leK (d n k : ℕ) : ℕ := (NeO d n k).size

/-- `p = 10 ℓe + 16 ℓd + 160`. -/
def pK (d n k : ℕ) : ℕ := 10 * leK d n k + 16 * Bit.PieceA.ld d + 160

theorem parK_p (d n k : ℕ) : (parK d n k).p = pK d n k := rfl

theorem tp_eq (d n k : ℕ) : tp d n k = 1 / 2 ^ pK d n k := rfl

theorem eh_eq (d n k : ℕ) : eh d n k = 1 / 2 ^ (pK d n k - 3 * leK d n k - 6 * Bit.PieceA.ld d - 64) := by
  simp only [eh, parK, parN, pK, leK, Bit.PieceA.ld]
  push_cast
  rfl

theorem NeO_pos (d n k : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) : 1 ≤ NeO d n k := by
  unfold NeO
  have h1 : 1 ≤ d ^ 3 := Nat.one_le_pow _ _ hd
  have h2 : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ hn
  have h3 : 1 ≤ 2 ^ (17 + k) := Nat.one_le_two_pow
  calc 1 = 1 * 1 * 1 * 1 := by ring
    _ ≤ 15 * 2 ^ (17 + k) * d ^ 3 * n ^ 4 := by gcongr; norm_num

/-- `2^160 N^10 d^16 2^{-p} ≤ 1` at `p = 10 len N + 16 len d + 160`. -/
theorem gen_u (N d : ℕ) :
    (2 : ℝ) ^ 160 * (N : ℝ) ^ 10 * (d : ℝ) ^ 16 * (1 / 2 ^ (10 * N.size + 16 * d.size + 160)) ≤ 1 := by
  have hN : (N : ℝ) ≤ 2 ^ N.size := by exact_mod_cast (Nat.lt_size_self N).le
  have hd : (d : ℝ) ≤ 2 ^ d.size := by exact_mod_cast (Nat.lt_size_self d).le
  have h : (2 : ℝ) ^ (10 * N.size + 16 * d.size + 160) = (2 ^ N.size) ^ 10 * (2 ^ d.size) ^ 16 * 2 ^ 160 := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; ring_nf
  rw [h, mul_one_div, div_le_one (by positivity)]
  have h1 : (N : ℝ) ^ 10 ≤ (2 ^ N.size) ^ 10 := pow_le_pow_left₀ (by positivity) hN 10
  have h2 : (d : ℝ) ^ 16 ≤ (2 ^ d.size) ^ 16 := pow_le_pow_left₀ (by positivity) hd 16
  calc (2 : ℝ) ^ 160 * (N : ℝ) ^ 10 * (d : ℝ) ^ 16 ≤ 2 ^ 160 * (2 ^ N.size) ^ 10 * (2 ^ d.size) ^ 16 := by gcongr
    _ = _ := by ring

/-- The slack: `2^64 d^6 N³ 2^{-p} ≤ 2^{-(p - 3 len N - 6 len d - 64)} ≤ 2^73 d^6 N³ 2^{-p}`. -/
theorem gen_eh (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    (2 : ℝ) ^ 64 * (d : ℝ) ^ 6 * (N : ℝ) ^ 3 * (1 / 2 ^ (10 * N.size + 16 * d.size + 160)) ≤
        1 / 2 ^ (10 * N.size + 16 * d.size + 160 - 3 * N.size - 6 * d.size - 64) ∧
      1 / (2 : ℝ) ^ (10 * N.size + 16 * d.size + 160 - 3 * N.size - 6 * d.size - 64) ≤
        (2 : ℝ) ^ 73 * (d : ℝ) ^ 6 * (N : ℝ) ^ 3 * (1 / 2 ^ (10 * N.size + 16 * d.size + 160)) := by
  set a := N.size with ha
  set b := d.size with hb
  have ha1 : 1 ≤ a := Nat.size_pos.mpr hN
  have hb1 : 1 ≤ b := Nat.size_pos.mpr hd
  have hNu : (N : ℝ) ≤ 2 ^ a := by exact_mod_cast (Nat.lt_size_self N).le
  have hdu : (d : ℝ) ≤ 2 ^ b := by exact_mod_cast (Nat.lt_size_self d).le
  have hNl : (2 : ℝ) ^ (a - 1) ≤ N := by exact_mod_cast Nat.lt_size.mp (by omega)
  have hdl : (2 : ℝ) ^ (b - 1) ≤ d := by exact_mod_cast Nat.lt_size.mp (by omega)
  have hsub : 10 * a + 16 * b + 160 - 3 * a - 6 * b - 64 = 7 * a + 10 * b + 96 := by omega
  rw [hsub]
  have e1 : (2 : ℝ) ^ (10 * a + 16 * b + 160) = 2 ^ (7 * a + 10 * b + 96) * (2 ^ a) ^ 3 * (2 ^ b) ^ 6 * 2 ^ 64 := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]; ring_nf
  have ea : (2 : ℝ) ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
  have eb : (2 : ℝ) ^ b = 2 * 2 ^ (b - 1) := by rw [← pow_succ']; congr 1; omega
  have hP : (0 : ℝ) < 2 ^ (7 * a + 10 * b + 96) := by positivity
  rw [e1]
  constructor
  · rw [mul_one_div, div_le_div_iff₀ (by positivity) hP, one_mul]
    have h1 : (N : ℝ) ^ 3 ≤ (2 ^ a) ^ 3 := pow_le_pow_left₀ (by positivity) hNu 3
    have h2 : (d : ℝ) ^ 6 ≤ (2 ^ b) ^ 6 := pow_le_pow_left₀ (by positivity) hdu 6
    calc (2 : ℝ) ^ 64 * (d : ℝ) ^ 6 * (N : ℝ) ^ 3 * 2 ^ (7 * a + 10 * b + 96)
        ≤ 2 ^ 64 * (2 ^ b) ^ 6 * (2 ^ a) ^ 3 * 2 ^ (7 * a + 10 * b + 96) := by gcongr
      _ = _ := by ring
  · rw [mul_one_div, div_le_div_iff₀ hP (by positivity), one_mul, ea, eb]
    have h1 : (2 ^ (a - 1) : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hNl 3
    have h2 : (2 ^ (b - 1) : ℝ) ^ 6 ≤ (d : ℝ) ^ 6 := pow_le_pow_left₀ (by positivity) hdl 6
    calc 2 ^ (7 * a + 10 * b + 96) * (2 * 2 ^ (a - 1)) ^ 3 * (2 * 2 ^ (b - 1)) ^ 6 * (2 : ℝ) ^ 64
        = 2 ^ 73 * (2 ^ (b - 1)) ^ 6 * (2 ^ (a - 1)) ^ 3 * 2 ^ (7 * a + 10 * b + 96) := by ring
      _ ≤ 2 ^ 73 * (d : ℝ) ^ 6 * (N : ℝ) ^ 3 * 2 ^ (7 * a + 10 * b + 96) := by gcongr

/-- `2^{B/2} 2^{-p} = 4 · 2^{len(n(d + 2))} > 4 n (d + 2)`. -/
theorem t2_tpK (d n k : ℕ) : 4 * (n : ℝ) * ((d : ℝ) + 2) ≤ (2 : ℝ) ^ ((parK d n k).B / 2) * tp d n k := by
  have hB : (parK d n k).B / 2 = pK d n k + (n * (d + 2)).size + 2 := by
    show 2 * (pK d n k + (n * (d + 2)).size + 2) / 2 = _
    omega
  have hlt := Nat.lt_size_self (n * (d + 2))
  have hlt' : ((n * (d + 2) : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (n * (d + 2)).size := by
    exact_mod_cast hlt
  rw [hB, tp_eq, pow_add, pow_add]
  push_cast at hlt'
  have h2p : (0 : ℝ) < 2 ^ pK d n k := by positivity
  field_simp
  nlinarith

/-! ## The reference at `δ_BL = 2^{-19-k}/(dn)³` -/

theorem NeO_cast (d n k : ℕ) : (NeO d n k : ℝ) = 2 ^ k * Bit.PieceA.Ne d n := by
  unfold NeO Bit.PieceA.Ne Bit.PieceA.NeN; push_cast; ring

theorem Ne0_pos (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) : 1 ≤ Bit.PieceA.Ne d n := by
  have : 1 ≤ NeO d n 0 := NeO_pos d n 0 hd hn
  have h := NeO_cast d n 0
  rw [pow_zero, one_mul] at h
  rw [← h]; exact_mod_cast this

theorem Ne_ge0 (d n k : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) : Bit.PieceA.Ne d n ≤ Ne d n k := by
  show _ ≤ (NeO d n k : ℝ)
  rw [NeO_cast]
  have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h0 := Ne0_pos d n hd hn
  nlinarith

theorem deltaO_le (d n k : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) : deltaO d n k ≤ Bit.Asm.deltaBL d n := by
  unfold deltaO Bit.Asm.deltaBL
  have h0 : (0 : ℝ) < ((d : ℝ) * n) ^ 3 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  apply div_le_div_of_nonneg_right _ h0.le
  rw [pow_add]
  have : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ 19 := by positivity
  nlinarith

theorem deltaO_third_le (d n k : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    deltaO d n k / 3 ≤ Real.exp (-14) / ((d : ℝ) * n) ^ 3 :=
  le_trans (div_le_div_of_nonneg_right (deltaO_le d n k hd hn) (by norm_num))
    (Bit.PieceA.deltaBL_third_le d n hd hn)

theorem poK_de (d n k : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) : (poK d n k).δe = 1 / Ne d n k := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [poK, AdversarialBco.Poly.df2oPar]
  rw [min_eq_left (deltaO_third_le d n k hd hn)]
  simp only [deltaO, Ne, NeO]
  push_cast
  rw [inv_pow]
  field_simp
  ring

theorem Le_eq (d n k : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) : Le d n k = 36 * Real.log (Ne d n k) := by
  have h : (poK d n k).Le = AdversarialBco.Poly.df2C0 * Real.log (1 / (poK d n k).δe) := rfl
  rw [Le, h, poK_de d n k hd hn, one_div_one_div, AdversarialBco.Poly.df2C0]

theorem Le_ge0 (d n k : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) : Bit.PieceA.Le d n ≤ Le d n k := by
  rw [Le_eq d n k hd hn, Bit.PieceA.Le]
  have h0 : (0 : ℝ) < Bit.PieceA.Ne d n := lt_of_lt_of_le one_pos (Ne0_pos d n hd hn)
  have := Real.log_le_log h0 (Ne_ge0 d n k hd hn)
  linarith

end AdversarialBco.Unified.BudK
