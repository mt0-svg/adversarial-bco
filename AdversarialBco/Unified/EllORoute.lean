/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Unified.EllOBrPre
public import AdversarialBco.Unified.EllOBis

@[expose] public section

/-!
# UNI-ELL (c): the ELL-O block on the oracle machine

`xellO L B sepc gc TB`: the start (`0`, `1` in the inner block's `u`, `u + 1`, `1` in its register `n0 + 4`, `0` in
the slot `o + 77` and in the register `rE + 2`, `lg d` in the register `rE + 58`), then ELL-R's route on the inner
block (the exits on `R < 1`, `r ≤ 0`, `e ≤ 0`, the constants up to `λ`)
with the branches of ELL-O (`xellBrO`) and BIS-O (`xbisBrO`), and the output flag copied from the inner block's
slot `o + 80` into the slot `o`. `XVO.ellO`: the block writes `ellOI I T` over `2^{ellExpO I}` (`EllOOut`).
-/

namespace AdversarialBco.Uni.EllO

open AdversarialBco AdversarialBco.Poly.Mach AdversarialBco.Bit.Transfer AdversarialBco.Bit.RQ Matrix

variable {d : ℕ}

set_option Elab.async false

/-! ## The command -/

/-- The start of the block. -/
def xstartO (L : Layout) (B : EllOBlk) : XCmd :=
  .seq (toX (VL.sconst L (B.o + 95) ((0 : ℤ) : ℚ)))
  (.seq (toX (VL.sconst L (B.o + 96) ((1 : ℤ) : ℚ)))
  (.seq (.prim (.frag (.nconst (B.rE + 69) 1)))
  (.seq (toX (VL.sconst L (B.o + 77) ((0 : ℤ) : ℚ)))
  (.seq (.prim (.frag (.nconst (B.rE + 2) 0)))
  (.seq (toX (VL.ncast L (B.o + 78) B.rd))
    (xclogS L (B.o + 79) (B.o + 78) (B.rE + 58) (B.rE + 69)))))))

/-- After the start: ELL-R's exits and constants up to `λ` on the inner block, then the branch. -/
def xellOMain (L : Layout) (B : EllOBlk) (sepc gc : XCmdO → XCmdO) (TB : XCmdO) : XCmdO :=
  xifSO L B.sRn B.sRd (.base (xellFail L B.inner))
    (xifSO L (B.o + 95) B.srn
      (xifSO L (B.o + 95) B.sen
        (.seq (.base (xellJ L B.inner (B.o + 95) (B.o + 155) (B.rE + 65)))
          (.ifN (B.rE + 69) B.rd (xellBrO L B sepc gc TB) (xbisBrO L B sepc gc TB)))
        (.base (xellFail L B.inner)))
      (.base (xellFail L B.inner)))

/-- **The ELL-O block** `xellO L B sepc gc TB`. -/
def xellO (L : Layout) (B : EllOBlk) (sepc gc : XCmdO → XCmdO) (TB : XCmdO) : XCmdO :=
  .seq (.base (xstartO L B)) (.seq (xellOMain L B sepc gc TB) (.base (xset L B.o (B.o + 80) (B.o + 77))))

/-! ## The bounds -/

/-- The magnitudes the block needs below `bt` (and `ℓ`), at both scales. -/
def bigO (I : EllOI d) (κ : ℕ) : ℕ :=
  64 * (ellOE I I.base.p + ellOE I (I.base.lam + 1) + ellOF I I.base.p + ellOF I (I.base.lam + 1) +
    cstX I I.base.p κ + cstX I (I.base.lam + 1) κ + I.eu + I.eτ + I.jg + I.eH + ellOSz I + d) +
    4500 * (ellSz I.base + d + 2) + 100

/-- The units of `xellOMain` past the exits. -/
def ellOMU (I : EllOI d) (κ Kt : ℕ) : ℕ := 6 + ellJU d (ellSz I.base) + ellBrOU I κ Kt + bisBrOU I κ Kt

/-- The units of `xellOMain`: `10` when `r ≤ 0` or `e ≤ 0` (an exit). -/
def ellOMUc (I : EllOI d) (κ Kt : ℕ) : ℕ := if 0 < I.r ∧ 0 < I.e then ellOMU I κ Kt else 10

/-- The units of the start `xstartO`. -/
def startOU (d : ℕ) : ℕ := 1 + (1 + (1 + (1 + (1 + (1 + (4 * d + 4))))))

/-- The units of `xellO`. -/
def ellOU (I : EllOI d) (κ Kt : ℕ) : ℕ := startOU d + (ellOMUc I κ Kt + 1)

/-! ## The result -/

theorem ellOI_none {I : EllOI d} {T : (Fin d → ℚ) → Bool} (h : I.R < 1 ∨ I.r ≤ 0 ∨ I.e ≤ 0) :
    ellOI I T = none := by
  unfold ellOI; exact ite_eq_left h

theorem ellOI_ell {I : EllOI d} {T : (Fin d → ℚ) → Bool} (hR : ¬ I.R < 1) (hr : 0 < I.r) (he : 0 < I.e)
    (hd : 2 ≤ d) : ellOI I T = ellO I T ∧ ellExpO I = I.base.p := by
  refine ⟨?_, ?_⟩
  · unfold ellOI; simp [hR, not_le.2 hr, not_le.2 he, show d ≠ 0 by omega, show d ≠ 1 by omega]
  · unfold ellExpO; simp [show d ≠ 1 by omega]

theorem ellOI_bis {I : EllOI d} {T : (Fin d → ℚ) → Bool} (hR : ¬ I.R < 1) (hr : 0 < I.r) (he : 0 < I.e)
    (hd : d = 1) : ellOI I T = bisO I T ∧ ellExpO I = I.base.lam + 1 := by
  subst hd
  exact ⟨by simp [ellOI, hR, not_le.2 hr, not_le.2 he], by simp [ellExpO]⟩

/-- The inner block holds the rowless problem: ELL-O's inputs and `0` in the register `rE + 2`. -/
theorem ellIn_inner {B : EllOBlk} {I : EllOI d} {κ : ℕ} {σ : Env d} (h : EllOIn B I κ σ)
    (hz : σ.nat (B.rE + 2) = 0) : EllIn B.inner I.base σ := by
  obtain ⟨e1, -, -, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, -, -⟩ := h
  exact ⟨e1, hz, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩

/-- ELL-O's inputs survive a change of the block's own cells. -/
theorem EllOIn.frame {L : Layout} {B : EllOBlk} {I : EllOI d} {κ : ℕ} {S N : ℕ → Prop} {Ar : ℕ → ℕ → Prop}
    {σ σ' : Env d} (hB : B.OK L 215 112 14) (h : EllOIn B I κ σ) (hF : FrameA S N Ar σ σ')
    (hS : ∀ y, S y → B.o ≤ y) (hN : ∀ j, N j → B.rE ≤ j) (hA : ∀ b k, Ar b k → B.aW ≤ b) : EllOIn B I κ σ' := by
  obtain ⟨-, -, -, -, -, -, hrd, hrK, hrκ, hsl, hsDf, hsRn, hsRd, hsrn, hsrd, hsen, hsed, haH, hag, haP, haf, hac⟩ :=
    hB
  have nS : ∀ y, y < B.o → σ'.sc y = σ.sc y := fun y hy => hF.2.1 y (fun h => by have := hS y h; omega)
  have nN : ∀ j, j < B.rE → σ'.nat j = σ.nat j := fun j hj => hF.1 j (fun h => by have := hN j h; omega)
  have nA : ∀ b k, b < B.aW → σ'.arr b k = σ.arr b k := fun b k hb =>
    hF.2.2.1 b k (fun h => by have := hA b k h; omega)
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17⟩ := h
  exact ⟨by rw [nN _ hrd, e1], by rw [nN _ hrK, e2], by rw [nN _ hrκ, e3], by rw [nS _ hsl, e4],
    by rw [nS _ hsDf, e5], by rw [nS _ hsRn, e6], by rw [nS _ hsRd, e7], by rw [nS _ hsrn, e8],
    by rw [nS _ hsrd, e9], by rw [nS _ hsen, e10], by rw [nS _ hsed, e11], fun i j => by rw [nA _ _ haH, e12 i j],
    fun j => by rw [nA _ _ hag, e13 j], fun i j => by rw [nA _ _ haP, e14 i j], fun j => by rw [nA _ _ haf, e15 j],
    by rw [nA _ _ hac, e16], fun j => by rw [nA _ _ hac, e17 j]⟩

end AdversarialBco.Uni.EllO
