/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Bit.ShadowAz
public import AdversarialBco.Bit.ShadowIface
public import AdversarialBco.Poly.Df2WorldDetProof
public import AdversarialBco.Poly.Df2EvAdMeas
public import AdversarialBco.Poly.Df2EvGProof
public import AdversarialBco.Poly.Df2EvYProof
public import AdversarialBco.Poly.Df2SIFactsProof
public import AdversarialBco.Poly.Df2EvSILQ
public import AdversarialBco.Poly.Df2EvSISDF
public import AdversarialBco.Poly.Df2EvSIDQ
public import AdversarialBco.Poly.Poly32OTop
public import AdversarialBco.Bit.ShadowStep2
public import AdversarialBco.Poly.Df2SetEAdV
public import AdversarialBco.Poly.Df2EvVSum
public import AdversarialBco.Poly.Df2EvSIRound

@[expose] public section

/-!
# W-EV: the measurability of P°'s epoch with the checked advice

The virtual epoch of P° started before round `a < n` is an instance of the advice form `Df2OnSetEAdV`
(Poly/Df2SetEAdV.lean). This file holds its clause (L1), jointly in the advice: `epochMeasV_inst` (`gauge_kTh_meas`,
`ext_kTh_measAd`, `nextAdv_measurable` on the graph of `K_ε` of `kTh`, `keps_kTh_graph`).
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

namespace AdversarialBco.Bit.Cpl

open AdversarialBco.RealRAM AdversarialBco.Poly AdversarialBco.Poly.Layer2

variable {d : ℕ}

/-- The graph of `K_ε` of the body of the instance is measurable. -/
theorem keps_kTh_graph {n : ℕ} {δ : ℝ} {K : Set (E d)} (hKc : IsClosed K) (hKconv : Convex ℝ K) (ε : ℝ) :
    MeasurableSet {q : PgSp d × (Fin d → ℝ) | q.2 ∈ df2KepsOf (kTh n δ K q.1) ε} := by
  have hm : Measurable fun q : PgSp d × (Fin d → ℝ) => (q.1, (WithLp.toLp 2 ((1 - ε)⁻¹ • q.2) : E d)) :=
    measurable_fst.prodMk ((PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_const_smul ((1 - ε)⁻¹) |>.comp measurable_snd))
  exact (mem_kTh_meas (n := n) (δ := δ) hKc hKconv PgMeas.pgGoodMeas).preimage hm

end AdversarialBco.Bit.Cpl
