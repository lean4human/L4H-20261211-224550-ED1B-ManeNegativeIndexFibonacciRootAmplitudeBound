# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mane’s conjectured upper bound for root amplitudes of negative-index generalized Fibonacci polynomials

## Original statement

    Let $F_{n,k}(x)$ be the generalized Fibonacci polynomials determined by the initial values and backward recurrence in the assumptions. If $F_{n,k}$ is nonzero and has a nonzero complex root, let $\zeta_{n,k}$ be the maximum of $|z|^k$ over all its nonzero complex roots $z$. Set $\zeta_{n,k}=0$ if $F_{n,k}$ is identically zero or has no nonzero complex roots.
    
    Mane conjectured that for every integer $k\ge 3$ and every integer $n<0$,
    $$
    \zeta_{n,k}\le \left\lfloor \frac{|n|}{k}\right\rfloor.
    $$

## Source or original work

    S. R. Mane, Identically vanishing k-generalized Fibonacci polynomials, arXiv preprint version four, 2026. Section Six, Conjecture Six dot Six, first sentence, printed page twenty.

## Definitions and assumptions

    For each integer $k\ge 3$, the polynomials lie in $\mathbb Z[x]$ and have initial values
    $$
    F_{1,k}(x)=1,\qquad F_{n,k}(x)=0\quad\text{for }2-k\le n\le 0.
    $$
    They satisfy the backward form of the recurrence for every integer $n$,
    $$
    F_{n,k}(x)=F_{n+k,k}(x)-\sum_{j=1}^{k-1}x^j F_{n+j,k}(x).
    $$
