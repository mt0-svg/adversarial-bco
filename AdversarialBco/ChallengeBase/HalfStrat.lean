/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
-- Comparator challenges, fifteenth module: the definition `halfStrat` of AdversarialBco/UnifiedLower/Sanity.lean, which
-- a witness of config-v25.json names, over the fourteenth module, alone in its module so that the auxiliary proof of
-- its numeral is its own, as in the solution (code/formal-proof/challenges.sh).
module

public import AdversarialBco.ChallengeBase.StatementMatched

@[expose] public section

namespace AdversarialBco

namespace UnifiedLower.LowerSanity

open RealRAM (Strategy)

/-- The constant strategy `1/2`. -/
noncomputable def halfStrat (d : ℕ) : Strategy d := fun _ _ _ _ => 1 / 2

end UnifiedLower.LowerSanity

end AdversarialBco
