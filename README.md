# The RAT-degree of maximum Nash welfare cake cutting

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25554441.svg)](https://doi.org/10.5281/zenodo.25554441)

**Yuanhongde Wang** · [ORCID](https://orcid.org/0009-0002-0915-1481) · Independent preprint · 16 December 2026

[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Problem source](https://arxiv.org/pdf/2502.18805v3#page=18) · [Scope](TARGET.md) · [Proof audit](REVIEW.md) · [Lean](lean/) · [Exact tests](verification/)

## Result

How many other agents' reports must a cake cutter know to make a lie safe against **every** completion and strictly beneficial against **some** completion?

For $n\ge2$ the answer for maximum Nash welfare is **$n-1$**, as conjectured by Hartman, Segal-Halevi and Tao in [Open Question 6.3](https://arxiv.org/pdf/2502.18805v3#page=18), under either convention:

- every report has **positive total**; densities can vanish on entire intervals;
- zero reports are allowed, and the rule first maximizes the number of agents obtaining positive utility, then the product of those positive utilities.

This holds for every deterministic selection among optimal allocations, including when all reports must be strictly positive piecewise-constant densities. For a single agent the degree is one.

**The convention at zero matters.** The source does not specify how to choose among allocations when one identically zero report makes the bare product vanish. Bare maximization alone does not determine a degree. A selector can even have degree zero while preserving envy-freeness and Pareto efficiency for $n\ge3$ on raw, unnormalized reports. Section 6 gives the two exceptional profiles. This is an existence example, not a claim about every selection.

## Why one unknown agent is enough

Let $T$ be the truth and $F$ the proposed lie. Consider an opponent reporting $F+\varepsilon T$. In the limit the opponent becomes a second copy of $F$. The perturbation selects a limiting allocation in which that **opponent** gets the greatest possible true value on the clone-optimal face. This does not assume the mechanism breaks ties in anyone's favor.

Safety now forces two budgets' worth of cells to have identical normalized bids under $F$ and $T$. For any fixed report of the last opponent, comparing equilibrium prices against both types bounds the true payoff of *every* maximizing lie allocation by that of truth. With full information the paper gives a strictly positive example gaining $1/8$ in true utility in the stated units, independently of ties.

## Reproduce

The exact tests use the Python standard library and rational arithmetic. Run with assertions enabled.

```sh
python3 -IB verification/verify.py
python3 -IB verification/stress.py
python3 -IB verification/strict_stress.py
sha256sum -c SHA256SUMS
```

The [main replay](verification/replay.log) includes 5,346 two-cell settings and 53,460 opponent comparisons. For each tested report it computes the entire interval of true payoffs over optimal ties, **not** all possible reports. The [independent checks](verification/strict_stress.py) include 66,028 strict cross-cell comparisons. These computations supplement the all-$n$ proof; they do not establish it by extrapolation.

With the pinned Lean 4.33.1 and Mathlib:

```sh
cd lean
lake exe cache get
./build.sh
```

All four source modules and all 37 [axiom reports](lean/build.log) were checked on a clean local build with warnings treated as errors. Only `propext`, `Classical.choice` and `Quot.sound` occur. The [main theorem](lean/PriceRule.lean), `MNW.no_gain`, derives the no-profit comparison from the four finite market certificates and the exposure conditions. It does not take the price floor or equality of the two budgets' bids as hypotheses. [The proof map](REVIEW.md#formal-statement-map) distinguishes this core from the paper's proof of the certificate and limiting interfaces. This is not an end-to-end verification of the cake mechanism.

Typeset with pdfLaTeX and Latin Modern via `./paper/build.sh`.

## Attribution

The question is from [Hartman, Segal-Halevi and Tao, EC 2025](https://doi.org/10.1145/3736252.3742658). The numbering follows [the extended paper, v3](https://arxiv.org/abs/2502.18805v3). EC is the source of the problem, not a venue for this preprint.

AI tools assisted with proof development, writing, formalization and internal review. This independent preprint has not undergone external peer review.

[MIT license](LICENSE) · [Citation data](CITATION.cff)
