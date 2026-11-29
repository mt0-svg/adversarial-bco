/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Poly.Df2ApMeasProof
public import AdversarialBco.Poly.Df2EvProc

@[expose] public section

/-!
# The round of an epoch as a function of the parameter, the mode, the draw and the noise

With the body and the losses functions of a parameter `θ` and the round maps measurable as `Df2EpochMeas` asks: the
round map is read through `roundOf`, which takes the parameter, the mode, the draw and the noise; `roundOf_eq`
factors it through the code of the mode (the tag, then the state on the tag `2`), and `measurable_ite_code` makes such
a factorisation measurable. The point `X = μ + (1 - λ) A ξ` (`xOf`) is measurable, and so is the value observed in a
round, `e_s(X) + pip(X) ε` (`yOf`), from the extension and the gauge.
-/

open MeasureTheory ProbabilityTheory
open Matrix
open scoped Matrix

namespace AdversarialBco.Poly

open ApMeas

namespace EvGY

variable {d : ℕ} (n : ℕ) (δ : ℝ) {m : ℕ} {Θ : Type} [MeasurableSpace Θ] (Kθ : Θ → Set (E d))
  (gθ : ℕ → Θ → E d → ℝ) (ap : ApFun d)

theorem measurable_ite_code {α : Type*} [MeasurableSpace α] {tag : α → Fin 3} (htag : Measurable tag)
    {f : α → Df2Mode d} (hf : Measurable f) :
    Measurable fun x => if tag x = 0 then Df2Mode.off else if tag x = 1 then Df2Mode.guard else f x :=
  Measurable.ite (htag (measurableSet_singleton 0)) measurable_const
    (Measurable.ite (htag (measurableSet_singleton 1)) measurable_const hf)

/-! ## The process on `Ω` -/

variable {Ω : Type} {m0 : MeasurableSpace Ω}

end EvGY

end AdversarialBco.Poly
