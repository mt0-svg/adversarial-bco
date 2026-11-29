/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Conj1.WorldAzAd
public import AdversarialBco.Poly.Df2WorldVE
public import AdversarialBco.StatementBitRAM

@[expose] public section

/-!
# The coupling layer: the coupled world, the checked advice routine, the clauses of the coupling

The paper's section on the coupling: the world layer (O1) of the reference, the pair layout of (W0d).

The bit learner BL is coupled to an exact reference P°: the epochs of D0 with the checked advice routine `apAdv` on
BL's position, run on the coupled world `WΩ = (gs, noise)` under `μ* = gaussStream ⊗ ν`.

This file holds the definitions the layer shares: the indices of the coupled world (`cIdx`, `idxC`, the draws `ξc`,
`ξg` and the coupling coordinates `zc`), the checked advice routine (`advPick`, `advOK`, `apAdv`), the two clauses of
the coupling, (O2-L) `CoupLaw` and (O2-C) `CoupTV` with the bound `tvB` of the coupling lemma, the round `cRoundA` of
P°, the regime `Regime`, the regret bound `bReg` of D0 and the failure budget `deltaRef` of P°.
-/

open MeasureTheory ProbabilityTheory

namespace AdversarialBco.Bit.Cpl

open AdversarialBco.RealRAM AdversarialBco.Poly AdversarialBco.Poly.Layer2
open AdversarialBco.Poly.Conj1 (fL)

variable {d : ℕ}

/-! ## The coupled world -/

/-- The index of role `c` in the block of round `t` on the Gaussian stream: blocks of `d + 5` even indices. Roles:
`c < d` the draw `ξ_t c`; `d` the padding of the draws (BL's sampler reads the draws in pairs, (W0d)); `d + 1` the
dither source `Z̃_t`; `d + 2` its padding; `d + 3`, `d + 4` the coupling coordinates `G^U_t`, `G^W_t`, read by the
coupling only. The odd indices are BL's other coins (its position under (POS-P)). -/
def cIdx (d t c : ℕ) : ℕ := 2 * (t * (d + 5) + c)

/-- The indices known before round `t`: the odd ones and the blocks of the rounds `< t`. -/
def idxC (d t : ℕ) : Set ℕ := {i | i % 2 = 1} ∪ {i | i < 2 * (t * (d + 5))}

theorem idxC_mono (d : ℕ) {s t : ℕ} (h : s ≤ t) : idxC d s ⊆ idxC d t := by
  rintro i (hi | hi)
  · exact Or.inl hi
  · exact Or.inr (lt_of_lt_of_le hi (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (d + 5) h)))

/-- The draw of round `t`. -/
def ξc (d t : ℕ) (ω : WΩ) : Fin d → ℝ := fun c => ω.1 (cIdx d t c)

/-- The draw group of round `t`: the draws and their padding (roles `c ≤ d`). -/
def ξg (d t : ℕ) (ω : WΩ) : Fin (d + 1) → ℝ := fun c => ω.1 (cIdx d t c)

/-- The coordinates of the coupling in round `t`: `(Z̃_t, G^U_t, G^W_t)` (roles `d + 1`, `d + 3`, `d + 4`). -/
def zc (d t : ℕ) (ω : WΩ) : Fin 3 → ℝ :=
  ![ω.1 (cIdx d t (d + 1)), ω.1 (cIdx d t (d + 3)), ω.1 (cIdx d t (d + 4))]

/-- The standard Gaussian law on `Fin k → ℝ`. -/
noncomputable abbrev gaussK (k : ℕ) : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k => gaussianReal 0 1

/-! ## The checked advice routine -/

/-- An advice: a candidate for the test call and one for line μ. -/
abbrev Adv (d : ℕ) : Type := (Fin d → ℝ) × (Fin d → ℝ)

/-- The candidate of a call at accuracy `e`: the test call has `e ≥ 1/2`, line μ has `e ≤ 1/16` in the regime. -/
noncomputable def advPick (v : Adv d) (e : ℝ) : Fin d → ℝ := if 1 / 2 ≤ e then v.1 else v.2

/-- The test of a candidate `x`: in `Q`, of norm at most `R`, within `e` of `ellF P w` at every rational point of
`Q`. -/
def advOK (Q : Set (Fin d → ℝ)) (R : ℝ) (P : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ) (e : ℝ) (x : Fin d → ℝ) :
    Prop :=
  x ∈ Q ∧ oNorm x ≤ R ∧ ∀ q : Fin d → ℚ, (fun i => (q i : ℝ)) ∈ Q → ellF P w x ≤ ellF P w (fun i => (q i : ℝ)) + e

open Classical in
/-- The checked advice routine: the candidate if it passes the test, else the proved routine `apCall`. -/
noncomputable def apAdv (v : Adv d) : ApFun d := fun Q a0 r R P w e =>
  if advOK Q R P w e (advPick v e) then some (advPick v e) else apCall Q a0 r R P w e

/-! ## The coupling (O2) -/

/-- (O2-L), the law clause of the coupling: `Coup m r z` is the coupled dither at the
shift `(m, r)` from the three coordinates `z = (Z̃, G^U, G^W)`; it is jointly Borel, and for every fixed `(m, r)` its
law under three standard Gaussians is `N(0, 1/4)`, the law of `Z/2`. -/
structure CoupLaw (Coup : ℝ → ℝ → (Fin 3 → ℝ) → ℝ) : Prop where
  meas : Measurable fun x : ℝ × ℝ × (Fin 3 → ℝ) => Coup x.1 x.2.1 x.2.2
  law : ∀ m r, (gaussK 3).map (Coup m r) = (gaussianReal 0 1).map (· / 2)

/-- The bound of the coupling lemma: `TV(N(m, r²/4), N(0, 1/4)) ≤ (|r - 1| + |m|)/min(r, 1)`. -/
noncomputable def tvB (m r : ℝ) : ℝ := (|r - 1| + |m|) / min r 1

/-- (O2-C), the coupling clause: at `r > 0` the coupled dither differs from `m + r Z̃/2` with probability at most the
bound of the coupling lemma. -/
def CoupTV (Coup : ℝ → ℝ → (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ m r, 0 < r → gaussK 3 {z | Coup m r z ≠ m + r * z 0 / 2} ≤ ENNReal.ofReal (tvB m r)

/-! ## BL's run as the coupling layer reads it, and the reference P° -/

/-- The round of P° at the position `q` with the routine `ap`: D0's round at the exact gauge of `kTh`. -/
noncomputable def cRoundA (n : ℕ) (δ : ℝ) (K : Set (E d)) (q : PgSp d) (ap : ApFun d) (ft : E d → ℝ) (nt : ℝ)
    (ξ : Fin d → ℝ) (ζ : ℝ) (m : Df2Mode d) : E d × Df2Mode d :=
  df2RoundGa (df2oPar d n δ) n K q (gauge (kTh n δ K q)) ap ft nt ξ ζ m

/-- The regret bound of D0, `B_n = 2 ρ/η + n ε + (2 n log(7/δe))^{1/2}`. -/
noncomputable def bReg (d n : ℕ) (δ : ℝ) : ℝ :=
  2 * ((df2oPar d n δ).rho / (df2oPar d n δ).eta) + n * (df2oPar d n δ).eps +
    Real.sqrt (2 * n * Real.log (7 / (df2oPar d n δ).δe))

/-- `δ_ref = n (149/168) δe + δe/7`. -/
noncomputable def deltaRef (d n : ℕ) (δ : ℝ) : ℝ :=
  n * (149 / 168 * (df2oPar d n δ).δe) + (df2oPar d n δ).δe / 7

end AdversarialBco.Bit.Cpl
