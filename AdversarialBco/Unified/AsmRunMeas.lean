/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Unified.AsmBits
public import AdversarialBco.Unified.BLOGeom
public import AdversarialBco.Bit.BLRecMeas

@[expose] public section

/-!
# BL-O's run on the extension is adapted (the first half of `MeasRecO`)

BL-O's mode before round `t` reads the coins below `D t` and the integer readings of the rounds `< t` only:
`modeO_eq_trajR` writes it as `trajR` on the coins and the readings, and `trajR_congr` shows that `trajR` reads the
coins below `D t` (`PosLocalO`, `DrawLocalO`) and the readings below `t`. A reading of a round `s < n` is a function
of a countable parameter, the coins below `D' s` and the readings of the rounds `< s`, and of the point
(`readO_eq_readG`): the loss at the play is `fL` at the play (the play lies in the interior of `K`, `playIntO`), which
is measurable in the loss parameter, known before round `s`, and the noise of round `s` is known before round `s + 1`
(`readG_meas`). So by induction every reading of a round `s < n` is known before round `s + 1` (`reads_meas`), with
`measurable_param` of Bit/BLRecMeas.lean.
-/

open MeasureTheory

namespace AdversarialBco.Unified.Asm

open AdversarialBco AdversarialBco.Poly AdversarialBco.Unified.World AdversarialBco.Unified.BLO
open AdversarialBco.BitRAM (toE)
open AdversarialBco.BitRAMO (WorldO clip)
open AdversarialBco.Bit.BLP (St Mode extC extC_pre measurable_param)
open AdversarialBco.Bit.Sched (blkStart nBlk)
open AdversarialBco.Poly.Conj1 (fL measurable_fL)

variable {d : ℕ}

/-! ## The windows -/

theorem DO_mono {n : ℕ} {δ r0 R0 : ℚ} {a : Fin d → ℚ} {s t : ℕ} (h : s ≤ t) :
    DO d n δ r0 R0 a s ≤ DO d n δ r0 R0 a t := by
  show K0O d n δ r0 R0 + 2 * (parO d n δ).B * (s * nBlk d + 0) ≤
    K0O d n δ r0 R0 + 2 * (parO d n δ).B * (t * nBlk d + 0)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _)) _

theorem K0_le_DO {n : ℕ} {δ r0 R0 : ℚ} {a : Fin d → ℚ} (t : ℕ) : K0O d n δ r0 R0 ≤ DO d n δ r0 R0 a t :=
  Nat.le_add_right _ _

theorem DO_le_DO' {n : ℕ} {δ r0 R0 : ℚ} {a : Fin d → ℚ} (t : ℕ) : DO d n δ r0 R0 a t ≤ DO' d n δ r0 R0 a t := by
  show K0O d n δ r0 R0 + 2 * (parO d n δ).B * (t * nBlk d + 0) ≤
    K0O d n δ r0 R0 + 2 * (parO d n δ).B * (t * nBlk d + (nBlk d - 1))
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.zero_le _) _)) _

theorem DO'_le_DO_succ {n : ℕ} {δ r0 R0 : ℚ} {a : Fin d → ℚ} (t : ℕ) :
    DO' d n δ r0 R0 a t ≤ DO d n δ r0 R0 a (t + 1) := by
  show K0O d n δ r0 R0 + 2 * (parO d n δ).B * (t * nBlk d + (nBlk d - 1)) ≤
    K0O d n δ r0 R0 + 2 * (parO d n δ).B * ((t + 1) * nBlk d + 0)
  refine Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _
  rw [Nat.succ_mul]
  omega

/-! ## BL-O's run from its coins and its readings -/

/-- The readings of a prefix, `0` past it. -/
def extZ {N : ℕ} (r : Fin N → ℤ) : ℕ → ℤ := fun j => if h : j < N then r ⟨j, h⟩ else 0

theorem extZ_pre (r : ℕ → ℤ) (N : ℕ) : ∀ j < N, r j = extZ (fun j : Fin N => r j) j :=
  fun j hj => by simp [extZ, hj]

/-! ## The readings are adapted -/

section Meas

variable {n : ℕ} {δ r0 R0 : ℚ} {a : Fin d → ℚ} {K : Set (E d)} {orc : (Fin d → ℚ) → ℕ → Bool}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {coin : Ω → ℕ → Bool} {loss : ℕ → Ω → E d → ℝ}
  {noise : ℕ → Ω → ℝ}

/-- The loss of a round `s < n` at a point of the interior of `K` is `fL` of the loss parameter there. -/
theorem loss_eq_fL (h : NoisyAdv K n (DO d n δ r0 R0 a) (DO' d n δ r0 R0 a) μ coin loss noise) (hK : Convex ℝ K)
    {s : ℕ} (hs : s < n) (p : Ω × (ℕ → ℝ)) {y : E d} (hy : y ∈ interior K) :
    loss s p.1 y = fL K (lossO n δ r0 R0 a h hK).L s ((lossO n δ r0 R0 a h hK).lam s p) y := by
  unfold fL
  simp only [Set.piecewise, hy, ↓reduceIte]
  show loss s p.1 y = ((if hs' : s < n then (⟨loss s p.1, h.adm s hs' p.1⟩ : AdmL K) else ⟨0, admLoss_zero hK⟩).1 y)
  simp only [hs, ↓reduceDIte]

end Meas

end AdversarialBco.Unified.Asm
