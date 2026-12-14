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

## Source attribution

Authors: S. R. Mane

Location: Section Six, Conjecture Six dot Six, first sentence, printed page twenty. The initial values and backward recurrence are on printed page two, and the root amplitude convention is on printed page nineteen.

S. R. Mane proposed the bound and specified how to treat polynomials with no nonzero roots and the zero polynomial.

Previous manuscript commit: `18c442118ea5e3c7285f8524262459a19fca3e58`

## 中文题名

Mane 关于负下标广义斐波那契多项式根幅的上界猜想

## 中文题面

设 $F_{n,k}(x)$ 为由假设中的初值和反向递推确定的广义斐波那契多项式。若 $F_{n,k}$ 非零且有非零复根，令 $\zeta_{n,k}$ 为它的所有非零复根 $z$ 的 $|z|^k$ 的最大值。若 $F_{n,k}$ 恒等为零或没有非零复根，则规定 $\zeta_{n,k}=0$。

Mane 猜想，对每个整数 $k\ge 3$ 和每个整数 $n<0$，均有
$$
\zeta_{n,k}\le \left\lfloor \frac{|n|}{k}\right\rfloor.
$$
