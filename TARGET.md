# Source and scope

**Original problem.** Eden Hartman, Erel Segal-Halevi and Biaoshuai Tao, [*It's Not All Black and White: Degree of Truthfulness for Risk-Avoiding Agents*](https://doi.org/10.1145/3736252.3742658), ACM EC 2025, pp. 996–1016. All question numbers and page links below refer to [arXiv:2502.18805v3](https://arxiv.org/abs/2502.18805v3).

[Section 6, Open Question 6.3, PDF p. 18](https://arxiv.org/pdf/2502.18805v3#page=18):

> What is the RAT-degree of the maximum Nash welfare mechanism?

The conjectured answer is $n-1$. This question is at the **opening of Section 6**. Subsection 6.3 is about connected pieces. This work does not address Questions 6.1 or 6.2.

- [Definitions 3.1–3.4, p. 7](https://arxiv.org/pdf/2502.18805v3#page=7) give the information and profitability quantifiers. One proposed misreport must be harmless at every common completion and strictly beneficial at at least one. With all opponents known, strict gain at that profile suffices.
- [Section 6, p. 17](https://arxiv.org/pdf/2502.18805v3#page=17) uses nonnegative, finitely piecewise-constant densities. Any fractional matrix on the common cells can be realized with finitely many closed intervals meeting only at endpoints. No connectedness restriction applies to this question.
- [Section 6, p. 18](https://arxiv.org/pdf/2502.18805v3#page=18) describes the product objective and states its fairness properties, without specifying a zero-total tie policy. The options in [Section 5.4, p. 14](https://arxiv.org/pdf/2502.18805v3#page=14) concern **indivisible goods**. Maximizing the number of positive utilities before the product specializes naturally to the product over all active agents for cake, since all can simultaneously have positive utility.
- Just before [Observation 6.4](https://arxiv.org/pdf/2502.18805v3#page=18) the source explicitly considers doubling a report. The additional fair, degree-zero bare-product example uses distinct raw reports of this kind and does not assert the same result when proportional reports are identified. The main theorem is unaffected by individual positive normalizations.

## Related work

[Segal-Halevi and Sziklai](https://doi.org/10.1007/s00199-018-1128-6) relate Nash-optimal cake cutting to competitive equilibrium. The short finite-cell certificate in the paper is included to track exactly what is preserved under refinements and ties. [Chen, Deng, Zhang and Zhang](https://doi.org/10.1007/978-3-642-31585-5_42) study incentive ratios for Fisher markets. A quantitative cap on possible improvement at a profile does not itself resolve the universal safety question.

No claim is made about indivisible goods, weighted Nash products, randomized allocation rules, Bayesian incentives, arbitrary measurable densities, or complexity in a cut-and-evaluate query model. No priority claim over unpublished or unindexed work is made.
