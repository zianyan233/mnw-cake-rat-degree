# An alternative proof by transferring expenditure

This optional argument replaces Proposition 6 of [the manuscript](paper/main.pdf) and uses the same Lemmas 3–5. The price comparison in the manuscript is shorter. The alternative explains the exchange tests in [verify.py](verification/verify.py) and [stress.py](verification/stress.py).

## Restoring a support without assuming a tie rule

Fix the unknown opponent report $U$ and refine the cells as in §4 of the paper. At the limiting clone allocation $A$ write $p$ for prices and $X$ for the set where either clone spends positively. Lemma 4 gives $t,f\le p$, with equality for both types on $X$. For the market with the lie, write $q=q_f$, $\lambda=\lambda_f$ and let $\rho_i$ denote the new multiplier of a known buyer whose normalized anchor bids are $a_i$. Lemma 5 gives $0<\lambda\le1$ and $q\ge\lambda p$ everywhere. On every positive focal purchase $q_g=\lambda p_g=\lambda f_g$.

There exists a maximizing allocation in this market whose positive focal spending lies entirely on $X$. It is only a comparison allocation; the mechanism need not choose it.

To see this, maximize focal spending on $X$ over the compact optimal face. Call a maximizer $B$. Prices do not change on this face because the reported utilities are unique. Suppose some focal spending in $B$ lies off $X$ at a cell $g$. Starting there, draw an arc from $d$ to $h$ whenever the same active known buyer $i$ spends positively on $d$ in $A$ and on $h$ in $B$. The reached cells lie in

$$
S=\{d:p_d>0,\ q_d=\lambda p_d\}.
$$

Indeed $g\in S$. Along an arc from $d\in S$, the old tight edge gives $a_{id}=p_d$, so $\rho_i\le\lambda$ by domination at $d$. At $h$,

$$
0<q_h=\rho_i a_{ih}\le\rho_i p_h\le\lambda p_h\le q_h .
$$

All inequalities are equalities, so $\rho_i=\lambda$, $h\in S$ and both endpoints are tight for $i$ at $q$.

If the reachable set $D$ missed $X$, its entire old expenditure would come from the set $J$ of known buyers spending positively there in $A$. Every member of $J$ spends a full unit there in $B$ by closure. Focal spending adds a strictly positive amount, yielding

$$
q(D)>\#J\ge p(D)\ge q(D)
$$

because $D\subseteq S$ and $\lambda\le1$. Thus there is a simple path from $g$ to a first cell of $X$. Transfer an equal small positive **cost** at prices $q$: move focal spending from the initial cell to the final one, and move the spending of each arc's buyer from its end to its start. All debits can be made smaller than the respective positive spending already present in $B$. Even a repeated buyer label cannot require the same debit twice, since the path has distinct cells. Each budget and each column's total cost are unchanged, and all path prices are positive. The altered entries remain tight, including the final focal entry because $f=p$ on $X$ and $q=\lambda p$ on $S$. Thus the matrix stays feasible and optimal but increases focal spending on $X$, a contradiction.

## Returning to actual utilities

At the comparison allocation, substituting $t$ for $f$ with multiplier $\lambda$ preserves domination and every paid tight edge because $t=p$ on $X$. On zero-price cells $\lambda t\le q=0$ as well. All budgets and clearing still hold. Thus the truthful utility, in units of $t$, is exactly $1/\lambda$ for every truthful optimizer.

Any **actual** lie allocation has normalized true payoff at most $1/\lambda$ by $\lambda t\le q$ everywhere and its unit budget. This yields the same no-profit inequality without choosing the allocated tie outcome.
