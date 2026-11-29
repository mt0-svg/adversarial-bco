/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import AdversarialBco.V25.Minimax
public import AdversarialBco.V25.Sanity
public import AdversarialBco.Matched.Sanity
public import AdversarialBco.LowerDeltaQ.Sanity
public import AdversarialBco.UnifiedLower.Sanity

@[expose] public section

/-!
# The theorems of StatementV25.lean

The solution module of the Comparator challenge of StatementV25.lean: the five theorems and the witnesses.

* `Grow.theoremGrowFixed`, `Grow.theoremGrowFixedProg` (V25/Grow.lean): the growing lower bound against losses fixed
  in advance, from the strategy of `TheoremGrowG` exposed and read free of the history (`V25.growG_prob_fixed`);
* `theoremLowerMain`, `theoremLowerMainProg` (V25/Lower.lean): the lower bound on every learner and every program,
  from `TheoremLowerUDQ` and `TheoremGrowFixed`;
* `theoremMinimaxTwoSided` (V25/Minimax.lean): from `TheoremUW`, `TheoremLowerUDProgQ` and `TheoremLowerMainProg`;
* the witnesses of V25/Sanity.lean and those it reuses from Matched/Sanity.lean, LowerDeltaQ/Sanity.lean and
  UnifiedLower/Sanity.lean, imported here so that one configuration certifies them next to the theorems.
-/
