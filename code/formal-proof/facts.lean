import Lean
import AdversarialBco.UW.TheoremU
import AdversarialBco.LowerDeltaQ.Minimax
import AdversarialBco.V25.Main
import AdversarialBco.Conj1BitHP.Main

/-! For the badges of ci.yml: the hypotheses of the main theorems of the five configurations (their binders whose type
is a proposition) and the axioms they use. Run with `lake env lean code/formal-proof/facts.lean`. -/

open Lean Meta in
#eval show MetaM Unit from do
  let mut hyps := 0
  let mut axs : Array Name := #[]
  for n in [``AdversarialBco.theoremUnified, ``AdversarialBco.UW.theoremUW,
      ``AdversarialBco.LowerDeltaQ.theoremLowerUDQ, ``AdversarialBco.LowerDeltaQ.theoremLowerUDProgQ,
      ``AdversarialBco.LowerDeltaQ.theoremMinimaxQ, ``AdversarialBco.theoremConj1LowerPolyDQ_holds,
      ``AdversarialBco.theoremLowerMain, ``AdversarialBco.theoremLowerMainProg,
      ``AdversarialBco.Grow.theoremGrowFixed, ``AdversarialBco.Grow.theoremGrowFixedProg,
      ``AdversarialBco.theoremMinimaxTwoSided, ``AdversarialBco.theoremConj1UpperBitHP] do
    let c ← getConstInfo n
    hyps := hyps + (← forallTelescope c.type fun xs _ =>
      xs.foldlM (fun k x => do return if ← isProp (← inferType x) then k + 1 else k) 0)
    for a in ← collectAxioms n do
      unless axs.contains a do axs := axs.push a
  IO.println s!"hypotheses {hyps}"
  IO.println s!"axioms {axs.size}"
  IO.println s!"sorryAx {axs.contains ``sorryAx}"
