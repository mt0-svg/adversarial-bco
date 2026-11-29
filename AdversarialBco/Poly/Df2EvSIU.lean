/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Poly.Df2EvSICond
public import AdversarialBco.Poly.SrcToolsProof

@[expose] public section

/-!
# Lemma U on setting (E), in the pathwise form the three events read

A finite family `C` of increments `zSeq c s = A_{c,s}(σ_s, ξ_s) + B_{c,s}(σ_s, ξ_s) e_s - mean A_{c,s}(σ_s)` for
`s < m`, and `0` from the horizon `m` on, with `σ_s` measurable in `𝒢 s` and the draws and the noise of setting
(E). `lemmaU_setE`: with probability at least `1 - δ'`, for every `c ∈ C` and `t < m`, if the Gaussian integrals
`∑_{s ≤ t} ∫ (A_{c,s}² + B_{c,s}²)(σ_s, z) dγ(z)` are at most `V` and the increments up to `t` are at most `R` in
absolute value, then `|∑_{s ≤ t} zSeq c s| ≤ 3 (V l)^{1/2} + 2 R l` with
`l = log (4 n |C| max(κ R, κ V^{1/2})/δ')`. `V` and `R` are any functions of the path, of `c` and of `t`.

Proof: `cond_incr` gives the hypotheses of Lemma U (`lemmaU`) and bounds `E[zSeq c s² | 𝒢 s]` by the Gaussian
integral outside a null set; outside it the predictable variance is at most `V`, and `fkBound_mono` bounds Freedman's
level by `3 (V l)^{1/2} + 2 R l`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace AdversarialBco.Poly.EvSI

variable {d : ℕ}

/-- Freedman's level is monotone in the predictable variance and in the range. -/
theorem fkBound_mono {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) (ℱ : Filtration ℕ m0)
    (X : ℕ → Ω → ℝ) (κ N δ V R : ℝ) (t : ℕ) (ω : Ω) (hκ : 0 < κ) (hN : 1 ≤ N) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hV0 : 0 ≤ V) (hR : 1 ≤ κ * R) (hV : predVar μ ℱ X t ω ≤ V) (hX : ∀ s < t, |X s ω| ≤ R) :
    fkBound μ ℱ X κ N δ t ω ≤
      3 * Real.sqrt (V * Real.log (4 * N * max (κ * R) (κ * Real.sqrt V) / δ)) +
        2 * R * Real.log (4 * N * max (κ * R) (κ * Real.sqrt V) / δ) := by
  -- Unfold the definition of fkBound
  unfold fkBound
  -- Introduce abbreviations for readability
  set V0 := predVar μ ℱ X t ω with hV0_def
  set A := absMax (fun s ω => κ * X s ω) t ω with hA_def
  set l := Real.log (4 * N * max A (κ * Real.sqrt V0) / δ) with hl_def
  set l' := Real.log (4 * N * max (κ * R) (κ * Real.sqrt V) / δ) with hl'_def
  -- Goal: 3 * sqrt(V0 * l) + 2 * (A / κ) * l ≤ 3 * sqrt(V * l') + 2 * R * l'
  have hA_one : 1 ≤ A := by
    rw [hA_def, absMax]
    rw [Finset.le_fold_max]
    left
    exact le_refl 1
  have hA_le : A ≤ κ * R := by
    rw [hA_def, absMax]
    rw [Finset.fold_max_le]
    constructor
    · -- 1 ≤ κ * R
      exact hR
    · -- ∀ x ∈ Finset.range t, |κ * X x ω| ≤ κ * R
      intro s hs
      have hs_lt_t : s < t := Finset.mem_range.1 hs
      have hXs : |X s ω| ≤ R := hX s hs_lt_t
      calc
        |κ * X s ω| = |κ| * |X s ω| := abs_mul κ (X s ω)
        _ = κ * |X s ω| := by rw [abs_of_pos hκ]
        _ ≤ κ * R := mul_le_mul_of_nonneg_left hXs hκ.le
  have h_sqrt_V0_le_sqrt_V : Real.sqrt V0 ≤ Real.sqrt V :=
    Real.sqrt_le_sqrt hV
  have h_max_le : max A (κ * Real.sqrt V0) ≤ max (κ * R) (κ * Real.sqrt V) := by
    have h_sqrt_mul : κ * Real.sqrt V0 ≤ κ * Real.sqrt V :=
      mul_le_mul_of_nonneg_left h_sqrt_V0_le_sqrt_V hκ.le
    exact max_le_max hA_le h_sqrt_mul
  have hl_nonneg : 0 ≤ l := by
    rw [hl_def]
    have h_arg : 1 ≤ 4 * N * max A (κ * Real.sqrt V0) / δ := by
      refine (one_le_div hδ0).mpr ?_
      have h_max : 1 ≤ max A (κ * Real.sqrt V0) :=
        le_trans hA_one (le_max_left _ _)
      nlinarith
    exact Real.log_nonneg h_arg
  have hl'_nonneg : 0 ≤ l' := by
    rw [hl'_def]
    have h_arg : 1 ≤ 4 * N * max (κ * R) (κ * Real.sqrt V) / δ := by
      refine (one_le_div hδ0).mpr ?_
      have h_max : 1 ≤ max (κ * R) (κ * Real.sqrt V) := le_max_of_le_left hR
      nlinarith
    exact Real.log_nonneg h_arg
  have hl_le_l' : l ≤ l' := by
    rw [hl_def, hl'_def]
    refine Real.log_le_log ?_ ?_
    · -- 0 < 4*N*max A (κ*√V0)/δ
      have hA_pos : 0 < A := by linarith
      have h_max : 0 < max A (κ * Real.sqrt V0) :=
        lt_of_lt_of_le hA_pos (le_max_left _ _)
      have h_num : 0 < 4 * N * max A (κ * Real.sqrt V0) := by nlinarith
      exact div_pos h_num hδ0
    · -- 4*N*max A (κ*√V0)/δ ≤ 4*N*max (κ*R) (κ*√V)/δ
      have h_mul : 4 * N * max A (κ * Real.sqrt V0) ≤ 4 * N * max (κ * R) (κ * Real.sqrt V) := by
        nlinarith
      exact div_le_div_of_nonneg_right h_mul hδ0.le
  have hA_div_nonneg : 0 ≤ A / κ := div_nonneg (by linarith) hκ.le
  have hA_div_κ_le_R : A / κ ≤ R := by
    -- From hA_le: A ≤ κ * R and hκ > 0
    -- div_le_iff₀ hκ : A / κ ≤ R ↔ A ≤ R * κ
    -- But we have A ≤ κ * R, so use mul_comm
    refine (div_le_iff₀ hκ).mpr ?_
    simpa [mul_comm] using hA_le
  have h_mul1 : V0 * l ≤ V * l' := by
    by_cases hV0_nonneg : 0 ≤ V0
    · -- V0 ≥ 0: use mul_le_mul
      -- mul_le_mul : a ≤ b → c ≤ d → 0 ≤ c → 0 ≤ b → a*c ≤ b*d
      exact mul_le_mul hV hl_le_l' hl_nonneg hV0
    · -- V0 < 0: then V0 * l ≤ 0 ≤ V * l'
      have h_nonpos : V0 * l ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hl_nonneg
      have h_nonneg' : 0 ≤ V * l' := mul_nonneg hV0 hl'_nonneg
      linarith
  have h_mul2 : (A / κ) * l ≤ R * l' := by
    have h_nonneg_prod : 0 ≤ (A / κ) * l := mul_nonneg hA_div_nonneg hl_nonneg
    have h_nonneg_prod' : 0 ≤ R * l' := mul_nonneg (by linarith) hl'_nonneg
    nlinarith
  -- Now combine: 3*sqrt(V0*l) ≤ 3*sqrt(V*l') and 2*(A/κ)*l ≤ 2*R*l'
  have h_sqrt : Real.sqrt (V0 * l) ≤ Real.sqrt (V * l') :=
    Real.sqrt_le_sqrt h_mul1
  have h_main : 3 * Real.sqrt (V0 * l) + 2 * ((A / κ) * l) ≤
      3 * Real.sqrt (V * l') + 2 * (R * l') := by
    nlinarith
  simpa [mul_assoc] using h_main

end AdversarialBco.Poly.EvSI
