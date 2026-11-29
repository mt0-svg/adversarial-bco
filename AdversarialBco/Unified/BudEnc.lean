/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Unified.BudInst
public import Mathlib
public import AdversarialBco.Unified.BudEncR
public import AdversarialBco.Bit.PieceA.Enc

@[expose] public section

/-!
# Lemma ENC of BL-O: PARAM at `k` as an `EncR`

Bit/PieceA/Enc.lean at `parK d n k`, `N_e(k) = 15 · 2^{17+k} d³ n⁴`: the precisions `η_e, η_1 ≤ 2^{-p-16}`,
`2^{-q}(1 + Le) ≤ 2^{-p-18}`, `2^{-pF} 2^40 N_e^2 d^4 ≤ 2^{-p}` (generic in `N_e` through its bit length,
`size_facts`), `encR d n k` reads PARAM's values at `parK d n k`, and `encR_ok` proves `EncR.OK (encR d n k)`
(Unified/BudEncR.lean) in `RunCaseK`. The leaves (`lnQ_err`, the roots, the roundings) are those of
Bit/PieceA/Enc.lean.
-/

namespace AdversarialBco.Unified.BudK

open AdversarialBco AdversarialBco.Unified.BLO
open AdversarialBco.Bit.BLP (lnQ lnErr sqrtDn sqrtUp rnd up dn)
open AdversarialBco.Bit.PieceA (ld lnQ_err sqrtDn_le_sqrt sqrt_le_sqrtDn_add one_le_sqrtDn sqrt_le_sqrtUp sqrtUp_le
  rnd_errR le_upR upR_le dnR_le sub_le_dnR)
open AdversarialBco.Unified.BudR (EncR)

/-! ## The precisions of PARAM -/

theorem parK_q (d n k : ℕ) : (parK d n k).q = pK d n k + 2 * (leK d n k).size + 24 := rfl

theorem parK_pF (d n k : ℕ) : (parK d n k).pF = pK d n k + 2 * leK d n k + 4 * ld d + 40 := rfl

theorem NeO_ge (d n k : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) : 2 ^ 20 * d ^ 3 ≤ NeO d n k ∧ 4 * d ≤ NeO d n k := by
  have h0 := Bit.PieceA.NeN_ge d n hd hn
  have hle : Bit.PieceA.NeN d n ≤ NeO d n k := by
    unfold Bit.PieceA.NeN NeO
    have : 2 ^ 17 ≤ 2 ^ (17 + k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    gcongr
  exact ⟨h0.1.trans hle, h0.2.trans hle⟩

theorem size_facts (d n k : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    21 ≤ leK d n k ∧ 3 * ld d + 18 ≤ leK d n k ∧ NeO d n k < 2 ^ leK d n k ∧ d < 2 ^ ld d ∧ (leK d n k).size ≤ leK d n k ∧
      leK d n k < 2 ^ (leK d n k).size ∧ (2 * d + 2).size ≤ leK d n k := by
  obtain ⟨h1, h2⟩ := NeO_ge d n k hd hn
  have hN := Nat.lt_size_self (NeO d n k)
  have hl1 : 1 ≤ ld d := Nat.size_pos.mpr hd
  have hld : 2 ^ (ld d - 1) ≤ d := Nat.lt_size.mp (by unfold ld at hl1 ⊢; omega)
  refine ⟨?_, ?_, hN, Nat.lt_size_self d, Nat.size_le.mpr Nat.lt_two_pow_self, Nat.lt_size_self _, ?_⟩
  · have h20 : 2 ^ 20 ≤ 2 ^ 20 * d ^ 3 := by
      have : 1 ≤ d ^ 3 := Nat.one_le_pow _ _ hd
      calc 2 ^ 20 = 2 ^ 20 * 1 := by ring
        _ ≤ 2 ^ 20 * d ^ 3 := by gcongr
    have : 20 < (NeO d n k).size := Nat.lt_size.mpr (le_trans h20 h1)
    unfold leK; omega
  · have h3 : 2 ^ (3 * ld d + 17) ≤ NeO d n k := by
      calc 2 ^ (3 * ld d + 17) = 2 ^ 20 * (2 ^ (ld d - 1)) ^ 3 := by
            rw [← pow_mul, ← pow_add]; congr 1; omega
        _ ≤ 2 ^ 20 * d ^ 3 := by gcongr
        _ ≤ NeO d n k := h1
    have : 3 * ld d + 17 < (NeO d n k).size := Nat.lt_size.mpr h3
    unfold leK; omega
  · apply Nat.size_le.mpr
    calc 2 * d + 2 ≤ 4 * d := by omega
      _ ≤ NeO d n k := h2
      _ < 2 ^ leK d n k := hN

/-- `2 s (4q + 1) 2^{p+16} ≤ 2^q` for `s ≤ ℓe`. -/
theorem lnErr_nat (d n k s : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) (hs : s ≤ leK d n k) :
    2 * s * (4 * (parK d n k).q + 1) * (2 ^ pK d n k * 2 ^ 16) ≤ 2 ^ (parK d n k).q := by
  obtain ⟨h21, hld, -, -, hls, hlX, -⟩ := size_facts d n k hd hn
  rw [parK_q] at *
  have hq : 4 * (pK d n k + 2 * (leK d n k).size + 24) + 1 ≤ 128 * leK d n k := by unfold pK; omega
  set X := 2 ^ (leK d n k).size with hXd
  have hX : 2 ^ (pK d n k + 2 * (leK d n k).size + 24) = 2 ^ pK d n k * 2 ^ 16 * (2 ^ 8 * X * X) := by
    rw [hXd, show pK d n k + 2 * (leK d n k).size + 24 = pK d n k + 16 + 8 + (leK d n k).size + (leK d n k).size by ring]
    simp only [pow_add]; ring
  rw [hX]
  have h1 : 2 * s * (4 * (pK d n k + 2 * (leK d n k).size + 24) + 1) ≤ 2 ^ 8 * X * X := by
    calc 2 * s * (4 * (pK d n k + 2 * (leK d n k).size + 24) + 1) ≤ 2 * leK d n k * (128 * leK d n k) := by gcongr
      _ = 2 ^ 8 * leK d n k * leK d n k := by ring
      _ ≤ 2 ^ 8 * X * X := by gcongr
  calc 2 * s * (4 * (pK d n k + 2 * (leK d n k).size + 24) + 1) * (2 ^ pK d n k * 2 ^ 16)
      = (2 ^ pK d n k * 2 ^ 16) * (2 * s * (4 * (pK d n k + 2 * (leK d n k).size + 24) + 1)) := by ring
    _ ≤ 2 ^ pK d n k * 2 ^ 16 * (2 ^ 8 * X * X) := by gcongr

theorem lnErr_le (d n k N : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) (hN : N.size ≤ leK d n k) :
    ((lnErr (parK d n k).q N : ℚ) : ℝ) ≤ tp d n k / 2 ^ 16 := by
  have h := lnErr_nat d n k N.size hd hn hN
  have h' : (2 * N.size * (4 * (parK d n k).q + 1) * (2 ^ pK d n k * 2 ^ 16) : ℝ) ≤ 2 ^ (parK d n k).q := by
    exact_mod_cast h
  simp only [lnErr, tp_eq]
  push_cast
  rw [div_le_iff₀ (by positivity), div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

theorem Le_le_size (d n k : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) : Le d n k ≤ 25 * leK d n k := by
  obtain ⟨-, -, hN, -⟩ := size_facts d n k hd hn
  have hN0 : (0 : ℝ) < Ne d n k := by
    have : (1 : ℝ) ≤ Ne d n k := by unfold Ne; exact_mod_cast NeO_pos d n k hd hn
    linarith
  have hlt : Ne d n k < 2 ^ leK d n k := by unfold Ne; exact_mod_cast hN
  have hlog : Real.log (Ne d n k) < leK d n k * Real.log 2 := by
    rw [← Real.log_pow]; exact Real.log_lt_log hN0 hlt
  have h2 := Real.log_two_lt_d9
  have hl0 : (0 : ℝ) ≤ leK d n k := by positivity
  rw [Le_eq d n k hd hn]; nlinarith

theorem eq_le (d n k : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    1 / (2 : ℝ) ^ (parK d n k).q * (1 + Le d n k) ≤ tp d n k / 2 ^ 18 := by
  obtain ⟨h21, -, -, -, -, hlX, -⟩ := size_facts d n k hd hn
  have hL := Le_le_size d n k hd hn
  have hX : (2 : ℝ) ^ (parK d n k).q =
      2 ^ pK d n k * 2 ^ 18 * (2 ^ 6 * (2 : ℝ) ^ (leK d n k).size * (2 : ℝ) ^ (leK d n k).size) := by
    rw [parK_q, show pK d n k + 2 * (leK d n k).size + 24 = pK d n k + 18 + 6 + (leK d n k).size + (leK d n k).size by ring]
    simp only [pow_add]; ring
  have hlX' : (leK d n k : ℝ) + 1 ≤ (2 : ℝ) ^ (leK d n k).size := by exact_mod_cast hlX
  have h21' : (21 : ℝ) ≤ leK d n k := by exact_mod_cast h21
  set X : ℝ := (2 : ℝ) ^ (leK d n k).size
  have hXX : (leK d n k : ℝ) + 1 ≤ X * X := by nlinarith
  have hnum : 1 + Le d n k ≤ 2 ^ 6 * X * X := by nlinarith
  have hX0 : 0 < X * X := by positivity
  rw [hX, tp_eq]
  calc 1 / (2 ^ pK d n k * 2 ^ 18 * (2 ^ 6 * X * X)) * (1 + Le d n k)
      ≤ 1 / (2 ^ pK d n k * 2 ^ 18 * (2 ^ 6 * X * X)) * (2 ^ 6 * X * X) := by gcongr
    _ = 1 / 2 ^ pK d n k / 2 ^ 18 := by
      have : X ≠ 0 := by positivity
      field_simp

theorem eF_le (d n k : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    1 / (2 : ℝ) ^ (parK d n k).pF * (2 ^ 40 * Ne d n k ^ 2 * (d : ℝ) ^ 4) ≤ tp d n k := by
  obtain ⟨-, -, hN, hdl, -⟩ := size_facts d n k hd hn
  have hN' : Ne d n k ≤ 2 ^ leK d n k := by unfold Ne; exact_mod_cast hN.le
  have hd' : (d : ℝ) ≤ 2 ^ ld d := by exact_mod_cast hdl.le
  have hN0 : (0 : ℝ) ≤ Ne d n k := by unfold Ne; positivity
  have hX : (2 : ℝ) ^ (parK d n k).pF = 2 ^ pK d n k * (2 ^ 40 * (2 ^ leK d n k) ^ 2 * (2 ^ ld d) ^ 4) := by
    rw [parK_pF]; simp only [pow_add, ← pow_mul]; ring
  rw [hX, tp_eq, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have : 2 ^ 40 * Ne d n k ^ 2 * (d : ℝ) ^ 4 ≤ 2 ^ 40 * (2 ^ leK d n k) ^ 2 * (2 ^ ld d) ^ 4 := by gcongr
  have h0 : (0 : ℝ) < 2 ^ pK d n k := by positivity
  nlinarith
/-! ## PARAM's values as an `EncR` -/

/-- `L0 = LOGINT_q(N_e)/2^q`, `η_e`, `L1 + η_1`. -/
def L0 (d n k : ℕ) : ℚ := lnQ (parK d n k).q (NeO d n k)
def ee (d n k : ℕ) : ℚ := lnErr (parK d n k).q (NeO d n k)
def l1Q (d n k : ℕ) : ℚ := lnQ (parK d n k).q (2 * d + 2) + lnErr (parK d n k).q (2 * d + 2)

theorem parK_Le (d n k : ℕ) : (parK d n k).Le = 36 * (L0 d n k - ee d n k) := rfl
theorem parK_eps (d n k : ℕ) : (parK d n k).eps = up (parK d n k).pF (14500 * d * (sqrtDn (parK d n k).q d + 1 / 2 ^ (parK d n k).q) *
    (36 * (L0 d n k + ee d n k)) ^ 5 / sqrtDn (parK d n k).q n) := rfl
theorem parK_lam (d n k : ℕ) : (parK d n k).lam = rnd (parK d n k).pF (1 / (725 * d * (parK d n k).Le ^ 2)) := rfl
theorem parK_eta (d n k : ℕ) :
    (parK d n k).eta = rnd (parK d n k).pF (sqrtDn (parK d n k).q d / ((parK d n k).Le * sqrtDn (parK d n k).q n)) := rfl
theorem parK_sig2 (d n k : ℕ) : (parK d n k).sig2 = rnd (parK d n k).pF (1 / (8 * (parK d n k).Le)) := rfl
theorem parK_rho (d n k : ℕ) : (parK d n k).rho = dn (parK d n k).pF (1450 * d ^ 2 * (parK d n k).Le ^ 3) := rfl
theorem parK_kapc (d n k : ℕ) :
    (parK d n k).kapc = rnd (parK d n k).pF ((parK d n k).eta * (parK d n k).lam / (4 * (1 - (parK d n k).lam) ^ 2)) := rfl
theorem parK_nu (d n k : ℕ) : (parK d n k).nu = rnd (parK d n k).pF (1 / (1 - (parK d n k).lam)) := rfl
theorem parK_R (d n k : ℕ) : (parK d n k).R = up (parK d n k).pF (134 * d * sqrtUp (parK d n k).q (l1Q d n k)) := rfl
theorem parK_sb (d n k : ℕ) :
    (parK d n k).sb = dn (parK d n k).pF (1 / ((NeO d n k : ℚ) ^ 2 * (parK d n k).R * ((parK d n k).R + 1))) := rfl
theorem parK_W (d n k : ℕ) :
    (parK d n k).W = up (parK d n k).pF ((parK d n k).R + 4 * d * sqrtUp (parK d n k).q ((NeO d n k : ℚ) / (parK d n k).Le)) := rfl
theorem parK_A0 (d n k : ℕ) : (parK d n k).A0 = rnd (parK d n k).p (sqrtUp (parK d n k).q (parK d n k).sig2) := rfl
theorem parK_B0 (d n k : ℕ) : (parK d n k).B0 = rnd (parK d n k).p (1 / sqrtUp (parK d n k).q (parK d n k).sig2) := rfl

/-- PARAM's values at `(d, n)` and their references. -/
noncomputable def encR (d n k : ℕ) : EncR where
  d := d
  n := n
  Ne := Ne d n k
  Le := Le d n k
  la := Real.log (2 * d + 2)
  tp := tp d n k
  eq := 1 / 2 ^ (parK d n k).q
  eF := 1 / 2 ^ (parK d n k).pF
  Lp := (parK d n k).Le
  Lh := ((36 * (L0 d n k + ee d n k) : ℚ) : ℝ)
  l1 := l1Q d n k
  rd := sqrtDn (parK d n k).q d
  rn := sqrtDn (parK d n k).q n
  sR := sqrtUp (parK d n k).q (l1Q d n k)
  sW := sqrtUp (parK d n k).q ((NeO d n k : ℚ) / (parK d n k).Le)
  sU := sqrtUp (parK d n k).q (parK d n k).sig2
  ep := (parK d n k).eps
  lm := (parK d n k).lam
  et := (parK d n k).eta
  sg := (parK d n k).sig2
  ro := (parK d n k).rho
  kp := (parK d n k).kapc
  nu := (parK d n k).nu
  Rp := (parK d n k).R
  sb := (parK d n k).sb
  Wp := (parK d n k).W
  A0 := (parK d n k).A0
  B0 := (parK d n k).B0

end AdversarialBco.Unified.BudK
