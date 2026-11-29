<h1 align="center">Optimal regret for adversarial bandit convex optimisation in polynomial time</h1>

<p align="center">
  <a href="https://github.com/mt0-svg/adversarial-bco/releases/latest/download/adversarial-bco.pdf"><img alt="Paper" src="https://img.shields.io/badge/Paper-PDF-b31b1b"></a>
  <a href="https://doi.org/10.5281/zenodo.24115413"><img alt="DOI" src="https://zenodo.org/badge/DOI/10.5281/zenodo.24115413.svg"></a>
  <a href="https://mt0-svg.github.io/adversarial-bco/run.html"><img alt="Lean Proved" src="https://img.shields.io/endpoint?url=https%3A%2F%2Fraw.githubusercontent.com%2Fmt0-svg%2Fadversarial-bco%2Fbadges%2Flean.json"></a>
  <a href="https://mt0-svg.github.io/adversarial-bco/run.html"><img alt="Lean Comparator" src="https://img.shields.io/endpoint?url=https%3A%2F%2Fraw.githubusercontent.com%2Fmt0-svg%2Fadversarial-bco%2Fbadges%2Fcomparator.json"></a>
  <a href="LICENSE"><img alt="License" src="https://img.shields.io/badge/License-Apache%202.0-blue"></a>
</p>

<p align="center"><i>This is AI-generated research: the results, proofs and code were found and written by AI.<br>Credit goes to all the humans whose work it builds on.</i></p>

## The result

In adversarial bandit convex optimisation a learner plays $`n`$ rounds in a convex body of $`\mathbb R^d`$ against convex losses with values in $`[0,1]`$, chosen by an adversary that sees the whole past, and observes only its loss, possibly with a subgaussian noise. We give a program of a random access machine with a weak membership oracle which, on every convex body given by such an oracle and two rational balls and for every rational $`\delta\in(0,1)`$ that it reads, plays each round in time polynomial in $`d`$, $`\ln n`$ and the bit lengths of $`\delta`$ and of the balls. With probability at least $`1-\delta`$ its regret is at most a constant times $`d^{3/2}\sqrt n\ln^5(2dn)+d\sqrt{n\ln(2/\delta)}\ln^{9/2}(2dn)`$, and the mean of its positive part is at most that bound plus $`n\delta`$. For $`d\ge4\cdot10^6`$, $`n\ge d^{10}`$, $`\delta<\frac12`$ and $`\ln(1/\delta)\le n/d^6`$, the minimax $`(1-\delta)`$-quantile of the regret on every such body is at least a constant times $`d^{3/2}\sqrt n/\ln d+d\sqrt{n\ln(1/\delta)}/(\ln d\sqrt{\ln n})`$, which the program attains up to a factor polylogarithmic in $`d`$ and $`n`$, and, for $`\ln(1/\delta)\ge60`$, losses fixed in advance already force the second term; the minimax mean of the positive part of the regret is at least a constant times $`d^{3/2}\sqrt n/\ln d`$, which the program attains up to such a factor at $`\delta=1/n`$. On the rational polytopes of Bubeck, Eldan and Lee a program of the same machine without an oracle has expected regret at most a constant times $`d^{3/2}\sqrt n\ln^5(2dn)`$, which with the lower bound on the cube proves their Conjecture 1 in their game, against an adversary that chooses each loss from the earlier plays, with time counted in bit operations. All proofs are formalized in Lean 4.

The question is Conjecture 1 of Bubeck, Eldan and Lee, [Kernel-based methods for bandit convex optimization](https://doi.org/10.1145/3453721), J. ACM 68 (2021) ([arXiv:1607.03084](https://arxiv.org/abs/1607.03084)). The upper bound holds on every convex body given by a weak membership oracle and two rational balls, and on the polytopes of their conjecture given by their constraints, with no oracle; the lower bound in mean holds on the cube, one of these polytopes. The regret $`d^{3/2}\sqrt n`$ up to logarithms against an adaptive adversary was obtained first by Bakhtiari, Jamieson, Lattimore and Ratliff, [arXiv:2611.33531](https://arxiv.org/abs/2611.33531).

```lean
theorem AdversarialBco.UW.theoremUW : TheoremUW
theorem AdversarialBco.theoremUnified : TheoremUnified
theorem AdversarialBco.LowerDeltaQ.theoremLowerUDQ : TheoremLowerUDQ
theorem AdversarialBco.LowerDeltaQ.theoremLowerUDProgQ : TheoremLowerUDProgQ
theorem AdversarialBco.Grow.theoremGrowFixed : TheoremGrowFixed
theorem AdversarialBco.Grow.theoremGrowFixedProg : TheoremGrowFixedProg
theorem AdversarialBco.theoremLowerMain : TheoremLowerMain
theorem AdversarialBco.theoremLowerMainProg : TheoremLowerMainProg
theorem AdversarialBco.theoremMinimaxTwoSided : TheoremMinimaxTwoSided
theorem AdversarialBco.theoremConj1UpperBitHP : TheoremConj1UpperBitHP
theorem AdversarialBco.theoremConj1LowerPolyDQ_holds : TheoremConj1LowerPolyDQ
```

`TheoremUW` (`AdversarialBco/StatementUW.lean`, over the machine of `AdversarialBco/StatementBitRAMO.lean`) is Theorem 1.2 of the paper: one program of the random access machine with logarithmic cost and a weak membership oracle, with its cost, space, play and coin clauses against every sequence of losses, noises and coins, and its regret bound with probability $`1-\delta`$ and in mean for every environment with its windows (Definition 1.1). `TheoremUnified` (`AdversarialBco/StatementUnified.lean`) is Corollary 1.3, the same bound written with one logarithm. `TheoremLowerUDQ` and `TheoremLowerUDProgQ` (`AdversarialBco/StatementMinimaxQ.lean`) are clauses (i) and (iii) of Theorem 1.4, the lower bound for every learner and for every program of the same machine. `TheoremGrowFixed` and `TheoremGrowFixedProg` are its clause (ii), the term that grows with $`\ln(1/\delta)`$, forced by losses fixed in advance; `TheoremLowerMain` and `TheoremLowerMainProg` are its clauses (iii) and (iv), the two terms together and the bound in mean; `TheoremMinimaxTwoSided` is Corollary 1.5, the minimax values bounded on both sides; these five are in `AdversarialBco/StatementV25.lean`. `TheoremConj1UpperBitHP` (`AdversarialBco/StatementConj1BitHP.lean`, over the machine without an oracle of `AdversarialBco/StatementBitRAM.lean`) is the upper half of Corollary 1.6: one program that reads the constraints of a rational polytope of the conjecture, with its cost and space per round, and its regret in mean and with probability $`1-1/n`$ against every randomised adversary without noise. `TheoremConj1LowerPolyDQ` (`AdversarialBco/StatementMinimaxQ.lean`) is the lower half, on the cube. `AdversarialBco/StatementConj1.lean` still defines `TheoremConj1Upper`, the theorem of version 2.0 on a machine with exact real numbers, because other statement files import its definitions; version 2.5 does not prove it (see [Versions](#versions)).

## What is checked

- **Lean 4.** The results are proved in Lean 4 with Mathlib, with no `sorry` and no axiom beyond `propext`, `Classical.choice` and `Quot.sound`: Theorem 1.2 (`AdversarialBco.UW.theoremUW`), Corollary 1.3 (`AdversarialBco.theoremUnified`), Theorem 1.4 (`AdversarialBco.LowerDeltaQ.theoremLowerUDQ` and `theoremLowerUDProgQ`, `AdversarialBco.Grow.theoremGrowFixed` and `theoremGrowFixedProg`, `AdversarialBco.theoremLowerMain` and `theoremLowerMainProg`), Corollary 1.5 (`AdversarialBco.theoremMinimaxTwoSided`) and Corollary 1.6 (`AdversarialBco.theoremConj1UpperBitHP` and `AdversarialBco.theoremConj1LowerPolyDQ_holds`).

  The statements are written out from the definitions of the paper in the `AdversarialBco/Statement*.lean` files; Section 7.1 of the paper explains them. Comparator checks each theorem against a copy of its statement files that imports only Mathlib (the five `config-*.json` files), and nanoda, a second implementation of the Lean kernel, checks the proofs again. The CI builds nanoda at its pinned commit with a one-line patch, `.github/nanoda-stack.patch`, which raises the stack of its worker threads from 16 MiB to 256 MiB, as a declaration of the proof of Theorem 1.2 needs, and changes no check. In the configuration of each theorem, Comparator also checks witnesses that its hypotheses can be met, so that none holds vacuously. Every other numbered statement of the paper is a step of these proofs; [`STATEMENTS.md`](STATEMENTS.md) gives the Lean declarations of each one.

The CI builds the package, reusing an earlier build from its cache or from the latest release. It fails on any other axiom, scans the sources for `sorry`, `admit` and `native_decide`, and runs Comparator with nanoda on each configuration.

## Layout


| Path | Content |
| --- | --- |
| `AdversarialBco/` | the Lean proof (Lean and Mathlib `v4.34.1`): `UW/` the program BL-O of the paper, which the Lean names BL-OW, and the proof of Theorem 1.2, with Corollary 1.3 (Section 4 and Appendix F); `Unified/` and `Bit/` the machine with the oracle and the parts of the program that `UW/` builds on (Section 3 and Appendix E); `Poly/` the reference learner and its regret (Section 2 and Appendices A to D) and Procedure PG (Appendix G); `Conj1/`, `Conj1Exp/` and `Conj1Poly/` the parts of the proofs of version 2.0 that the proofs above use; `Conj1BitHP/`, `Conj1Bit/` and the `Poly*` files of `Unified/` the program on a polytope and the upper half of Corollary 1.6 (Section 4.3); `LowerDelta/`, `LowerDeltaQ/`, `Lower/`, `UnifiedLower/`, `Conj1Lower/`, `Conj1LowerPolyD/` and `Grow/` the lower bounds and the lower half of Corollary 1.6 (Section 5 and Appendix H); `V25/` the proofs of clauses (ii) to (iv) of Theorem 1.4 and of Corollary 1.5 (Sections 5.8 to 5.11); `Minimax/` and `Matched/` the minimax game, its values and the minimax statements of version 2.4; `Body/`, `Body2/`, `Gauss/` and `Lemmas.lean` tools on Gaussian laws and convex sets, with Gaussian concentration and the lemmas of Maiti2026Power listed under Built on |
| `AdversarialBco/Statement*.lean` | the definitions of the statements |
| `AdversarialBco/Challenge*.lean`, `AdversarialBco/ChallengeBase/`, `config-*.json` | the Comparator challenges (the statement files copied by `code/formal-proof/challenges.sh`, the theorems with `sorry`) and the Comparator configurations |
| `paper/` | the TeX source |
| `code/formal-proof/` | the scripts of the CI (build, sequential build in the sandbox, challenges, axioms, badges); `code/README.md` describes them |

## Check and reuse

Fast check, with the build of the release:

```sh
lake exe cache get          # Mathlib, from its cache
lake build :release         # this package, from the release archive
lake build --no-build       # nothing left to build
rm -f .lake/build/lib/lean/AdversarialBco/Challenge*.* .lake/build/ir/AdversarialBco/Challenge*.*
# then Comparator with each config-*.json, as .github/workflows/ci.yml runs it
```

On one machine, Comparator with nanoda at 4 threads takes between 376 s and 682 s per configuration (unified 466 s, uw 376 s, v25 682 s, minimax-q 595 s, conj1-bit-hp 517 s), with a memory peak of 11 GiB, the cap of the runs, page cache included: a Comparator job needs a runner with at least 12 GiB of memory, 16 GiB to be safe. The full build from an empty build directory takes 1 h 6 min at 3 threads, with a peak of 8.3 GiB. The outputs of Comparator, with those of every other check of the CI run, are in `verification-v2.5.0.tar.gz`, an asset of the release.

Full check, from source:

```sh
lake exe cache get && code/formal-proof/clean_build.sh
rm -f .lake/build/lib/lean/AdversarialBco/Challenge*.* .lake/build/ir/AdversarialBco/Challenge*.*
# then Comparator with each config-*.json, as for the fast check
```

As a dependency (Lean and Mathlib `v4.34.1`):

```toml
[[require]]
name = "adversarial-bco"
git = "https://github.com/mt0-svg/adversarial-bco"
rev = "v2.5.0"
```

then `lake update adversarial-bco`, `lake exe cache get` and `lake build`, which downloads the build archive of the release.

## Versions

Version 2.5 states the results of version 2.4 once each, the strongest form as a theorem and the others as its corollaries, and strengthens the lower bound. The bound of version 2.4 matched in $`\delta`$ (its Theorem 1.5) is now Theorem 1.2, and the bound with one logarithm (its Theorem 1.2) is Corollary 1.3. The two lower bounds of version 2.4 (its Theorems 1.3 and 1.6) are now Theorem 1.4: its term in $`\ln(1/\delta)`$, clause (ii), is forced by losses fixed in advance, where version 2.4 stated it for losses that may read the earlier plays, and its clause (iv) states the two terms together. The two minimax theorems of version 2.4 (its Theorems 1.4 and 1.7) are now Corollary 1.5, which bounds the minimax values on both sides, and its Corollary 1.8 is Corollary 1.6.

Every theorem of version 2.4 is covered except `theoremConj1Upper`, the theorem on the real RAM, which the next paragraph names. `UW.theoremUW`, `theoremUnified`, `LowerDeltaQ.theoremLowerUDQ`, `LowerDeltaQ.theoremLowerUDProgQ`, `LowerDeltaQ.theoremMinimaxQ`, `theoremConj1UpperBitHP` and `theoremConj1LowerPolyDQ_holds` are unchanged, and Comparator checks each of them. The statements `TheoremGrowG`, `TheoremGrowGProg` and `TheoremMinimaxMatched` of `AdversarialBco/StatementMatched.lean` are unchanged and follow from those of version 2.5 by `AdversarialBco.V25.V25Sanity.growG_of_growFixed`, `growGProg_of_growFixedProg` and `minimaxMatched_of_twoSided`, which Comparator checks with `config-v25.json`; the declarations of version 2.4 that proved them, `Grow.theoremGrowG`, `Grow.theoremGrowGProg` and `Matched.theoremMinimaxMatched`, are removed with the steps of their proofs in `AdversarialBco/Grow/Main.lean` and `AdversarialBco/Matched/Main.lean`.

Version 2.5 implies the theorems of the earlier versions, with no hypothesis the earlier ones did not carry, except in five places:

- the theorem of versions 2.0 to 2.4 on the real RAM, `theoremConj1Upper` (`TheoremConj1Upper` of `AdversarialBco/StatementConj1.lean`), is not carried, nor the steps that only its proof used: the real RAM, with exact real arithmetic, exact square roots, exponentials and logarithms, two exact spectral instructions, exact Gaussian draws and an exact membership oracle, each one step, is a more powerful machine than the random access machine of Theorem 1.2, so a bound on its steps is the weaker statement, and Theorem 1.2 is the version of that theorem on bits. What is lost is its cost per round: on the real RAM every round after the first took a number of steps polynomial in $`d`$ and $`\ln(2dn/\delta)`$, with no dependence on $`\ln(R_0/r_0)`$, where the cost of a round in Theorem 1.2 also depends on the bit lengths of $`\delta`$ and of the balls (Section 6 of the paper);
- the bound in mean of the lower bound has the constant $`3.71\cdot10^{-9}`$, read from the bound with probability at $`\delta=\frac12`$, where versions 2.0 to 2.3 state $`7\cdot10^{-9}`$;
- the upper bounds carry $`\ln^5`$ where version 1.0 has $`\ln^{3/2}`$, and the minimax corollaries of version 1.0, over its own classes of learners, are not restated;
- the upper bound of version 2.0 on the polytopes of Bubeck, Eldan and Lee (its Theorem 1.3), on the real RAM with a noise and every confidence $`\delta`$, is not carried; Corollary 1.6 states the upper bound on these polytopes on the random access machine without an oracle and without noise, as versions 2.1 to 2.4 do;
- the one-round inequality of version 1.0 (its Proposition 2.2, Theorem 3.1 and Lemma 7.13) has no counterpart.

## Built on

- [Lean 4](https://github.com/leanprover/lean4) and [Mathlib](https://github.com/leanprover-community/mathlib4) (Apache 2.0): the formalization.
- [Comparator](https://github.com/leanprover/comparator), [lean4export](https://github.com/leanprover/lean4export) and [landrun](https://github.com/zouuup/landrun): the check of the statements in CI.
- [nanoda](https://github.com/ammkrn/nanoda_lib) of Chris Bailey (Apache 2.0): the second implementation of the Lean kernel, built by the CI with the stack patch above, which Comparator runs to check again every declaration the theorems depend on.
- [Maiti2026Power](https://github.com/RemyDegenne/Maiti2026Power) of Rémy Degenne (Apache 2.0), commit `b9431dd9b3811779479d1ea108e51268eb7b24ce`: gradient bounds and integrability under Gaussian laws, in `AdversarialBco/Gauss/Integrability.lean`, ported from `Maiti2026Power/ForLMLExplore/Probability/GaussianMGF.lean` and `.../Analysis/Calculus/Gradient.lean` (names moved into `AdversarialBco.Gauss`, the `IsGaussian.` prefixes of the exponential moment lemmas dropped; no proof changed).

## Citation

```bibtex
@misc{adversarial-bco,
  title     = {Optimal regret for adversarial bandit convex optimisation in polynomial time},
  author    = {{mt0-svg}},
  year      = {2026},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.24115413},
  url       = {https://doi.org/10.5281/zenodo.24115413}
}
```

## Contact

Questions and corrections: [open an issue](https://github.com/mt0-svg/adversarial-bco/issues/new/choose).

## License

Apache 2.0 (`LICENSE`, `NOTICE`).
