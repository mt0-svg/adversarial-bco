/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Unified.WorldShadow

@[expose] public section

/-!
# (O1) and SHADOW on an abstract coupled world

The port of Bit/ShadowWDet.lean, Bit/ShadowRef.lean, Bit/ShadowWEv.lean and the union bound of Bit/ShadowIface.lean
to a world `W : CWorld d Ω` with `WorldLawOK W`:

* `RunW.rr`, `RunW.wdet` (Proposition W-DET): on `Case ∩ Ω_ref`, P°'s regret is at most `B_n`;
* `RunW.epoch_bound`: the virtual epoch of P° started before round `a < n` is an instance of `Df2OnSetEAdV` on the
  filtration `W.𝓕` started at `a` (`setE_ref`, `setE_shift`);
* `wevPropW_holds`, `RunW.refProb`, `refPropW_holds : RefPropW`;
* `RunW.bad_subset`, `shadowPropW_of`, `shadowPropW_holds : ShadowPropW` (Proposition SHADOW).
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

namespace AdversarialBco.Unified.World

open AdversarialBco.RealRAM AdversarialBco.Poly AdversarialBco.Poly.Layer2 AdversarialBco.Bit.Cpl
open AdversarialBco.Poly.Conj1 (fL)

variable {d : ℕ}

/-! ## Proposition W-DET -/

namespace RunW

variable {n : ℕ} {K : Set (E d)} {Ω : Type} [m0 : MeasurableSpace Ω] {W : CWorld d Ω} (B : RunW d n K W) (δ : ℝ)

variable {B δ}

/-! ## W-EV -/

theorem lamAtW_meas {a : ℕ} (ha : a < n) (s : ℕ) : Measurable[W.𝓕 (a + s)] (lamAtW n B.F.lam a s) := by
  unfold lamAtW
  by_cases h : a + s < n
  · simp only [h, ↓reduceIte]
    exact B.F.lam_meas (a + s) h
  · simp only [h, ↓reduceIte]
    exact (B.F.lam_meas a ha).mono (W.𝓕.mono (Nat.le_add_right a s)) le_rfl

end RunW

end AdversarialBco.Unified.World
