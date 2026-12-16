# Proof and verification map

**Question.** [EC 2025, extended paper v3, §6, Open Question 6.3](https://arxiv.org/pdf/2502.18805v3#page=18). The theorem concerns deterministic selection with equal shares of bargaining power. See [scope](TARGET.md) and [manuscript](paper/main.pdf).

## The interfaces to check

1. **Order of quantifiers.** Fix a focal truth $T$, proposed deviation $F$ and known opponents $K$. The same $F$ must be safe for every completion. If there are several unknown reports and one profitable completion, fixing all but one at that completion preserves both properties. Keep all known reports fixed while the last one varies.
2. **Optimality certificate.** Common cells are unit supplies with values including length. Every feasible matrix has an interval implementation. Strict concavity of log welfare gives unique active **reported utilities**, not unique allocations. The first-order transfer condition makes every purchase tight at the maximum normalized bid, and active expenditures are one. The converse follows from the arithmetic–geometric mean inequality. No uniqueness of true payoffs after a lie is assumed.
3. **Exposure, not a tie choice.** The same unknown report $F+\varepsilon T$ is used on both sides. A subsequential limit of selected lie allocations maximizes the second clone's true value on the clone-optimal face. The truthful limit utility $z$ is unique. A zero-price anchor cell with positive true value goes entirely to the perturbing opponent before taking the limit. Equal-cost swaps between the two clone bundles then supply the exchange inequality. No continuity of the selector is needed.
4. **Prices and changing meshes.** On an additional breakpoint, keep each old fraction constant and split whole-cell values and prices by relative lengths. This transports the old certificates and exposure conditions, including each cross-multiplied inequality. It is not a new choice of the old allocation. The new report may be inactive. All common buyers face the same report on the two sides.
5. **Payoffs.** In normalized units $t=T/z$, $f=F/u$ where $u$ is the clone utility, the lie pays at most $1/\lambda_f$ while truth pays $1/\lambda_t$. The price argument proves $\lambda_t\le\lambda_f$. Multiplication by $z>0$ gives the comparison in the original units, for every actual maximizing selection.
6. **Full information.** In §5 the strict price inequalities leave each nonfocal buyer one tight cell. Hence every optimal allocation gives the displayed shares to the focal buyer. The gain $1/8$ is in the stated whole-cell units; a positive normalization preserves its sign.
7. **Zero types.** A true zero type cannot gain. Under the active product a zero deviation can receive only cells valued by no active opponent, whose true value is already guaranteed at truth. This argument is separate from the market comparison with active $T,F$. In §6 the two overrides are deliberately **not** a rule for maximizing the active product: when $c=2$ the active product is $3c/8<c/2$. Outside the exact opponent profile the scale-invariant default responds identically to both constant reports. This is an existence result under the *bare* product, not a failure of Theorem 1.

## Formal statement map

Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. All symbols below are in the `MNW` namespace.

| Source | What is formal |
| --- | --- |
| [PriceBase](lean/PriceBase.lean) | `Bid` records quantities, prices, a positive multiplier, bid domination, tightness on receipts and a budget. `Board` records a main and an auxiliary buyer, a finite set of common unit-budget buyers and clearing **in money**. `Bid.moved` and `Board.compare` prove the scaled expenditure comparison behind Lemma 2. |
| [PriceFloor](lean/PriceFloor.lean) | `Board.cap`, `floor_all` and `price_on_purchase` give Lemma 5 for a buyer covering both clone supports. `rate_compare` compares focal multipliers against one fixed last opponent, the first step in Proposition 6. |
| [PriceAnchor](lean/PriceAnchor.lean) | `Exposure` specifies three normalized rates, safety at the limiting anchor, zero true value of free focal receipts there and the exchange inequality. `no_overbid`, `x_eq`, `t_cover`, `no_drop`, `prices_eq` and `t_le` derive Lemma 4. In particular, coverage by the true type is **derived**, not assumed in the main implication. |
| [PriceRule](lean/PriceRule.lean) | `perturb_order` verifies the scalar inequality before passage to the limit. `gain` checks the strict arithmetic gain of §5. `Bid.budget_value`, `no_gain_of_cover` and `no_gain` finish the normalized utility comparison. |
| [Probe](lean/Probe.lean) | 37 axiom reports, including `MNW.no_gain`; [recorded output](lean/build.log) uses only `propext`, `Classical.choice` and `Quot.sound`. |

In `MNW.no_gain` the four input markets are `O` for $(f,f,K)$, `R` for $(t,f,K)$, `F` for $(f,U,K)$ and `T` for $(t,U,K)$. The auxiliary budget in the latter two is the same $B\le1$: use $1$ if active and $0$ with zero coefficients otherwise. Omit the known zero reports from the common budget list. The supplied exposure conditions concern only `O` and `R`. The conclusion directly compares true values of the focal receipts in `F` and `T`.

The proof that a specified cake mechanism provides those certificates and exposure conditions is on paper, as are compactness, the optimality characterization, the physical construction, the strategy quantifiers, the all-size example and the zero cases. The Lean theorem is a **core implication**, not an end-to-end theorem about an implemented optimizer.

## Cross-checks

The main argument in §4 compares the two price vectors directly. A separate derivation [using exchanges](SUPPORT.md) gives the same conclusion and explains the support-transfer tests; it is not needed by the paper or the Lean files. Both derivations and the $n\ge3$ raw-report example underwent separate internal mathematical checks.

- [Main replay](verification/verify.py): 28 paired witness tests across 14 sizes, two raw overrides at 13 sizes, 12 transfer chains and 5,346 two-cell settings with 53,460 opponent comparisons. The two-cell solver considers the full optimal spending interval and free goods. A *fixed* $\varepsilon=1/1024$ harmed all 514 settings in this grid with a possible strict gain; there is no claim that this fixed value works in general.
- [Independent exposure and exchange tests](verification/stress.py): five exact perturbations against 22 tied anchor allocations each, repeated buyer labels along a simple exchange path, an inactive buyer and a previously free cell. The sparse auxiliary witness used here gains $1/4$; this is not the strictly positive example in §5.
- [Independent positive witness](verification/strict_stress.py): all equalities and 66,028 strict across-cell inequalities at $n=2,\ldots,20,32,64,96,128$.

A clean run checked the four source modules and the probe using Lean’s module setup mechanism, one thread, and warnings as errors. The distribution includes [a portable Lake-environment replay](lean/build.sh). The finite checks are exact rational diagnostics, not a replacement for the proofs.
