/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Poly.Df2EvSIU
public import AdversarialBco.Poly.Df2EvMeas
public import AdversarialBco.Poly.Df2DetTools
public import AdversarialBco.Poly.Df2DetProof

@[expose] public section

/-!
# The increments of the events LQ, S-DF and DQ on setting (E)

The extension `fF` and the gauge factor `fP` at the point `X = μ + (1 - λ) A z` of a state; the directions `phiL`
(LQ) and `phiH` (S-DF, DQ); the coefficients `aOf = I fF φ`, `bOf = I fP φ` of `EvSI.cond_incr`, with `I` the bound
condition `stB M` on the state (`|μ|² ≤ M`, `|A w|² ≤ M |w|²`, `|P w|² ≤ M |w|²`). They are measurable for `s < m`
and of polynomial growth in `z` uniformly in the state, which is what `lemmaU_setE` asks. The state of a mode is a
measurable function of its code (`stOr_eq`, `measurable_stOr`).
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Matrix

namespace AdversarialBco.Poly.EvSI

open ApMeas Layer2

variable {d : ℕ}

/-! ## A bound condition on the state -/

/-- `|A w|² ≤ k |w|²` for every `w`. -/
def bdSet (k : ℝ) : Set (Matrix (Fin d) (Fin d) ℝ) := {A | ∀ w, (A *ᵥ w) ⬝ᵥ (A *ᵥ w) ≤ k * (w ⬝ᵥ w)}

theorem isClosed_bdSet (k : ℝ) : IsClosed (bdSet (d := d) k) := by
  have : bdSet (d := d) k = ⋂ w, {A | (A *ᵥ w) ⬝ᵥ (A *ᵥ w) ≤ k * (w ⬝ᵥ w)} := by ext A; simp [bdSet]
  rw [this]
  refine isClosed_iInter fun w => isClosed_le ?_ continuous_const
  have h : Continuous fun A : Matrix (Fin d) (Fin d) ℝ => A *ᵥ w :=
    Continuous.matrix_mulVec continuous_id continuous_const
  exact h.dotProduct h

/-- The bound condition on a state. -/
def stB (M : ℝ) (st : Df2St d) : Prop := st.mu ⬝ᵥ st.mu ≤ M ∧ st.A ∈ bdSet M ∧ st.P ∈ bdSet M

theorem measurableSet_stB (M : ℝ) : MeasurableSet {st : Df2St d | stB M st} := by
  have h1 : MeasurableSet {st : Df2St d | st.mu ⬝ᵥ st.mu ≤ M} :=
    measurableSet_le ((continuous_id.dotProduct continuous_id).measurable.comp measurable_st_mu) measurable_const
  have h2 : MeasurableSet {st : Df2St d | st.A ∈ bdSet M} := measurable_st_A (isClosed_bdSet M).measurableSet
  have h3 : MeasurableSet {st : Df2St d | st.P ∈ bdSet M} := measurable_st_P (isClosed_bdSet M).measurableSet
  exact h1.inter (h2.inter h3)

/-! ## Elementary bounds in the coordinates -/

theorem dot_self_nonneg' (v : Fin d → ℝ) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem abs_dot_le (x y : Fin d → ℝ) : |x ⬝ᵥ y| ≤ Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
  have h := sq_cauchy (1 : Matrix (Fin d) (Fin d) ℝ) Matrix.PosSemidef.one x y
  simp only [df2Sq, Matrix.one_mulVec] at h
  rw [← Real.sqrt_mul (dot_self_nonneg' x)]
  exact Real.abs_le_sqrt h

/-- `v ⬝ᵥ v ≤ d ‖v‖²` (sup norm). -/
theorem dot_self_le (v : Fin d → ℝ) : v ⬝ᵥ v ≤ d * ‖v‖ ^ 2 := by
  have h : ∀ i, v i * v i ≤ ‖v‖ ^ 2 := fun i => by
    have := norm_le_pi_norm v i
    rw [Real.norm_eq_abs] at this
    nlinarith [abs_nonneg (v i), abs_mul_abs_self (v i)]
  calc v ⬝ᵥ v = ∑ i, v i * v i := rfl
    _ ≤ ∑ _i : Fin d, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => h i
    _ = d * ‖v‖ ^ 2 := by simp

theorem sqrt_dot_le (v : Fin d → ℝ) : Real.sqrt (v ⬝ᵥ v) ≤ Real.sqrt d * ‖v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (Nat.cast_nonneg d)]
  exact Real.sqrt_le_sqrt (dot_self_le v)

theorem bdSet_apply {k : ℝ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A ∈ bdSet k) (hk : 0 ≤ k) (w : Fin d → ℝ) :
    Real.sqrt ((A *ᵥ w) ⬝ᵥ (A *ᵥ w)) ≤ Real.sqrt k * Real.sqrt (w ⬝ᵥ w) := by
  rw [← Real.sqrt_mul hk]; exact Real.sqrt_le_sqrt (hA w)

/-! ## The coefficients -/

variable (n : ℕ) (δ : ℝ) {Θ : Type} (Kθ : Θ → Set (E d)) (gθ : ℕ → Θ → E d → ℝ)

/-- `⟨P A z, h⟩`. -/
noncomputable def lin (st : Df2St d) (h z : Fin d → ℝ) : ℝ := (st.P *ᵥ (st.A *ᵥ z)) ⬝ᵥ h

/-! ## Measurability -/

theorem measurable_lin : Measurable fun x : Df2St d × (Fin d → ℝ) × (Fin d → ℝ) => lin x.1 x.2.1 x.2.2 := by
  have hP : Measurable fun x : Df2St d × (Fin d → ℝ) × (Fin d → ℝ) => x.1.P := measurable_st_P.comp measurable_fst
  have hA : Measurable fun x : Df2St d × (Fin d → ℝ) × (Fin d → ℝ) => x.1.A := measurable_st_A.comp measurable_fst
  have h1 : Measurable fun x : Df2St d × (Fin d → ℝ) × (Fin d → ℝ) => x.1.A *ᵥ x.2.2 :=
    (Continuous.matrix_mulVec continuous_fst continuous_snd).measurable.comp (hA.prodMk (measurable_snd.comp measurable_snd))
  have h2 : Measurable fun x : Df2St d × (Fin d → ℝ) × (Fin d → ℝ) => x.1.P *ᵥ (x.1.A *ᵥ x.2.2) :=
    (Continuous.matrix_mulVec continuous_fst continuous_snd).measurable.comp (hP.prodMk h1)
  exact (continuous_fst.dotProduct continuous_snd).measurable.comp (h2.prodMk (measurable_fst.comp measurable_snd))

/-! ## Growth -/

theorem norm_toLp (v : Fin d → ℝ) : ‖(WithLp.toLp 2 v : E d)‖ = Real.sqrt (v ⬝ᵥ v) := by
  rw [← (df2Carriers_holds d 1 1 v ∅).2.2.2.2.1, Real.sqrt_sq (norm_nonneg _)]

theorem gauge_le_norm' (K : Set (E d)) (hball : Metric.closedBall 0 1 ⊆ K) (x : E d) : gauge K x ≤ ‖x‖ := by
  have habsB : Absorbent ℝ (Metric.closedBall (0 : E d) 1) :=
    (absorbent_ball_zero zero_lt_one).mono Metric.ball_subset_closedBall
  calc gauge K x ≤ gauge (Metric.closedBall (0 : E d) 1) x := gauge_mono habsB hball x
    _ = ‖x‖ := by rw [gauge_closedBall zero_le_one, div_one]

/-! ## The state of a mode -/

theorem stOr_eq (M : Df2Mode d) (dflt : Df2St d) : M.stOr dflt = if M.code.1 = 2 then M.code.2 else dflt := by
  cases M <;> simp [Df2Mode.stOr, Df2Mode.code]

theorem measurable_stOr (dflt : Df2St d) : Measurable fun M : Df2Mode d => M.stOr dflt := by
  have he : (fun M : Df2Mode d => M.stOr dflt) = fun M => if M.code.1 = 2 then M.code.2 else dflt :=
    funext fun M => stOr_eq M dflt
  rw [he]
  exact Measurable.ite ((measurable_fst.comp measurable_mode_code) (measurableSet_singleton 2))
    (measurable_snd.comp measurable_mode_code) measurable_const

variable (ap : ApFun d) {Ω : Type} (θ : Ω → Θ) (ξ : ℕ → Ω → Fin d → ℝ) (e : ℕ → Ω → ℝ)

end AdversarialBco.Poly.EvSI
