/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Poly.Df2Layer2

@[expose] public section

/-!
# Setting (E) with an adapted parameter and an advice per round

`Df2OnSetEAdV` runs the routine `apθ (ψ s ω)` in round `s` of the epoch, an advice `ψ s` measurable in `𝒢 (s + 1)`:
the context is `df2CtxAtF d n δ (Kθ (θ 0 ω)) (fun s => apθ (ψ s ω))`. The round map after the observation is jointly
measurable in the parameter and the advice (`Df2EpochMeasV`), so the mode process stays adapted; the increments of
round `s` never read the routine.

The five Props `Df2EvGPropAdV`, ..., `Df2EvDQPropAdV` carry the events and the constants of the five budgets G, Y, LQ,
S-DF, DQ. At `apNone`, the routine that always fails, `Df2EpochMeasV` gives `Df2EpochMeas` (`Df2EpochMeasV.none`).
-/

open MeasureTheory ProbabilityTheory
open Matrix
open scoped Matrix

namespace AdversarialBco.Poly

variable {d : ℕ}

/-- (L1) with an advice: the gauge and the extensions as in `Df2EpochMeas`, and the round map after the observation
with the routine `apθ v` jointly measurable in the parameter, the advice, the state, the draw and the observation. -/
def Df2EpochMeasV (p : Df2OPar) (n m : ℕ) {Θ : Type} [MeasurableSpace Θ] {V : Type} [MeasurableSpace V]
    (Kθ : Θ → Set (E d)) (gθ : ℕ → Θ → E d → ℝ) (apθ : V → ApFun d) : Prop :=
  (Measurable fun x : Θ × E d => gauge (Kθ x.1) x.2) ∧
  (∀ s < m, Measurable fun x : Θ × E d => df2Ext p (Kθ x.1) (gθ s x.1) x.2) ∧
  Measurable fun x : (Θ × V) × Df2St d × (Fin d → ℝ) × ℝ =>
    df2NextAP (apθ x.1.2) p n (df2KepsOf (Kθ x.1.1) p.eps) x.2.1 x.2.2.1 (x.2.1.A *ᵥ x.2.2.1) x.2.2.2

end AdversarialBco.Poly
