/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Bit.BLLink

@[expose] public section

/-!
# BL's run record and the frozen interfaces of the run proposition

This file builds BL's run record `blRun R` (`Run` of Bit/ShadowIface.lean) from the pure function of Bit/BLPure.lean,
and freezes the statements that the proof of the run proposition of BL is cut into:

* piece A: the real inequalities `BudOK d n` on the constants of the lemma of the errors of a round (namespace `Bud`);
* piece C (`RoundC`): one round of BL against one round of P°'s virtual epoch (Lemmas TRACK, TRACK-2, SEL, VAL,
  GUARD with E1 to E18), deterministic.

Two choices of the record, both invisible to the run proposition:

* the loss parameter of round `t` is BL's history before round `t` in the type `HistQ d` with the discrete
  sigma-field; it is the history itself when that history is measurable at `cσ d t` (which piece B's prefix lemma gives)
  and `0` otherwise, so that the record is defined with no proof obligation;
* the losses are those of the strategy when it is admissible (`AdmStrat`), `0` otherwise.

The shift and the advice are read at P°'s mode before the round; they are not
trivial only when both learners are in mode `run`.
-/

namespace AdversarialBco.Bit.BLP

open MeasureTheory
open AdversarialBco.BitRAM
open AdversarialBco.RealRAM (Strategy lossAd polytope)
open AdversarialBco.Poly
open AdversarialBco.Poly.Layer2 (kTh WΩ)
open AdversarialBco.Poly.Conj1 (fL)
open AdversarialBco.Bit.Cpl
open AdversarialBco.Bit.Asm
open Matrix

variable {d : ℕ}

/-! ## Casts and norms -/

/-- A rational vector as a real one. -/
def cV (v : Fin d → ℚ) : Fin d → ℝ := fun i => (v i : ℝ)

/-- A rational matrix as a real one. -/
def cM (M : Matrix (Fin d) (Fin d) ℚ) : Matrix (Fin d) (Fin d) ℝ := M.map ((↑) : ℚ → ℝ)

/-- The spectral norm of a real matrix (the operator norm on `E d`). -/
noncomputable def opN (M : Matrix (Fin d) (Fin d) ℝ) : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖

/-! ## The record -/

/-! ### The shift -/

/-- P°'s point `X°_t = μ° + (1 - λ) A° ξ_t` from the state `so`. -/
noncomputable def refX (p : Df2OPar) (so : Df2St d) (ξ : Fin d → ℝ) : Fin d → ℝ := so.mu + (1 - p.lam) • (so.A *ᵥ ξ)

/-- P°'s `pt°(X) = max(1, gauge(X)/(1 - ε))` for the body `Kt`. -/
noncomputable def refPt (p : Df2OPar) (Kt : Set (E d)) (X : Fin d → ℝ) : ℝ :=
  max 1 (gauge Kt (WithLp.toLp 2 X) / (1 - p.eps))

/-! ### The advice -/

/-- P°'s test function after the update of a round, `Xi(y) = η(l' - G'·y) - 2 Φ'(y)`, written as
`κ + h·y - yᵀP'y`: the triple `(κ, h, P') = (η l' - 2k', 2b' - η G', P')` with the values of `df2NextAP`. -/
noncomputable def refTest (p : Df2OPar) (so : Df2St d) (ξ : Fin d → ℝ) (Y : ℝ) :
    ℝ × (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ :=
  let w := so.A *ᵥ ξ
  let u := so.P *ᵥ w
  let g := (Y / (1 - p.lam)) • u
  let c := p.eta * p.kap * p.lam * p.k0 * Y
  let a := 1 - c
  let P' := a • so.P + c • vecMulVec u u
  let b' := so.b + c • ((u ⬝ᵥ so.mu) • u - so.P *ᵥ so.mu)
  let k' := so.k + c / 2 * ((u ⬝ᵥ so.mu) ^ 2 - so.mu ⬝ᵥ (so.P *ᵥ so.mu))
  let G' := so.G + g
  let l' := so.l + g ⬝ᵥ so.mu
  (p.eta * l' - 2 * k', 2 • b' - p.eta • G', P')

open Classical in
/-- The selection of the selection lemma for the concave quadratic `F y = κ + h·y - yᵀPy`, the threshold
`T` and the ball `(c0, r)`: BL's point `p` unless BL fires and `F p > T`; then the point of the segment from `p` to
`c0 + r v` (`v = -∇F(c0)/|∇F(c0)|`, the first basis vector if the gradient vanishes) where `F = T` first, the root
`t* = 2α₀/((α₁² + 4α₀α₂)^{1/2} - α₁)` of `α₀ + α₁ t - α₂ t² = F(p + t (q - p)) - T`. -/
noncomputable def selT (κ : ℝ) (h : Fin d → ℝ) (P : Matrix (Fin d) (Fin d) ℝ) (T : ℝ) (c0 : Fin d → ℝ) (r : ℝ)
    (p : Fin d → ℝ) (fire : Bool) : Fin d → ℝ :=
  let F := fun y : Fin d → ℝ => κ + h ⬝ᵥ y - y ⬝ᵥ (P *ᵥ y)
  if fire = true ∧ T < F p then
    let gr := h - (P + Pᵀ) *ᵥ c0
    let v : Fin d → ℝ := if gr = 0 then fun i => if (i : ℕ) = 0 then 1 else 0 else (oNorm gr)⁻¹ • (-gr)
    let dv := (c0 + r • v) - p
    let α0 := F p - T
    let α1 := (h - (P + Pᵀ) *ᵥ p) ⬝ᵥ dv
    let α2 := dv ⬝ᵥ (P *ᵥ dv)
    p + (2 * α0 / (Real.sqrt (α1 ^ 2 + 4 * α0 * α2) - α1)) • dv
  else p

/-- BL's line μ answer, read off the mode after the round: the mean of a continued state, else `0`. -/
def muOf : Mode d → Fin d → ℚ
  | .run st => if st.first then 0 else st.mu
  | _ => 0


end AdversarialBco.Bit.BLP
