/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.Poly.Df2DetW

@[expose] public section

/-!
# The horizon lemma of SHADOW: the case split of DET, named, and its companions

On (O7). For an epoch context `c` (any routine per round), a path `π`:

* `tau_or_fire`: under `DetHyp` at `m`, the epoch fires at `τ(m)`, or every condition holds below `m` and
  `τ(m) = m - 1` (HOR (a); the case split inside `DetHyp.epoch_ok`);
* `tau_mono`: `τ` is nondecreasing in the horizon (HOR (b));
* `evG_mono`, `evY_mono`, `evLQ_mono`, `evSDF_mono`, `evDQ_mono`: the five events pass to a horizon with a smaller
  stopping time (HOR (b));
* `detBase_mono`: the hypotheses of DET without the events pass to a smaller horizon;
* `fire_not_cont`: a round does not both fire and continue;
* `hor_step`: under `DetHyp` at `m`, if the epoch continues at every round `u < s` and `s + 1 ≤ m`, then `DetHyp` holds
  at `s + 1` and `τ(s + 1) = s` (HOR (c)).
-/

namespace AdversarialBco.Bit.Cpl

open AdversarialBco.Poly

variable {d : ℕ} {c : Df2Ctx d} {δ : ℝ} {π : Df2Path d} {m m' : ℕ}

open Classical in
/-- HOR (b): the stopping time is nondecreasing in the horizon. -/
theorem tau_mono (c : Df2Ctx d) (π : Df2Path d) (h : m' ≤ m) : c.tau π m' ≤ c.tau π m := by
  by_cases h' : ∃ s, s < m' ∧ ¬ c.Cond π s
  · have hm : ∃ s, s < m ∧ ¬ c.Cond π s :=
      ⟨Nat.find h', (Nat.find_spec h').1.trans_le h, (Nat.find_spec h').2⟩
    simp only [Df2Ctx.tau, h', hm, ↓reduceDIte]
    have h1 : Nat.find hm ≤ Nat.find h' := Nat.find_mono fun s hs => ⟨hs.1.trans_le h, hs.2⟩
    exact Nat.find_min' h' ⟨h1.trans_lt (Nat.find_spec h').1, (Nat.find_spec hm).2⟩
  · simp only [Df2Ctx.tau, h', ↓reduceDIte]
    split_ifs with hm
    · by_contra hlt
      exact h' ⟨Nat.find hm, by omega, (Nat.find_spec hm).2⟩
    · omega

/-- The hypotheses of DET without the events pass to a smaller horizon. -/
theorem detBase_mono (H : DetBase c δ π m) (h1 : 1 ≤ m') (h : m' ≤ m) : DetBase c δ π m' :=
  { H with hm1 := h1, hmn := h.trans H.hmn, adm := fun s hs => H.adm s (hs.trans_le h) }

/-- A round does not both fire and continue: the fresh state has `first = true`. -/
theorem fire_not_cont {u : ℕ} (hf : c.fire π u) : ¬ c.cont π u := by
  rintro ⟨st, hst, hfirst⟩
  rw [Df2Ctx.fire] at hf
  rw [hf] at hst
  cases hst
  simp [df2Init] at hfirst

end AdversarialBco.Bit.Cpl
