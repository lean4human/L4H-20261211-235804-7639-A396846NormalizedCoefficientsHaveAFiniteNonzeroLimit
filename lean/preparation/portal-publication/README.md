# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A finite nonzero limit for the normalized coefficients of OEIS A396846

## Original statement

    The normalized coefficients of the sequence converge to a finite, nonzero limit. In other words, there exists $\ell\in\mathbb{R}$ with $\ell\ne 0$ such that
    
    $$\lim_{n\to\infty}\frac{a(n)}{4^n\,n!\,(n+1)!}=\ell.$$

## Source or original work

    Paul D. Hanna, OEIS entry A396846, third comment and first formula.

## Definitions and assumptions

    Let $a(n)$, for integers $n\ge 1$, be the integer sequence defined by the following formal power series identity over $\mathbb{Q}$.
    
    $$\sum_{n\ge 1}\frac{a(n)}{n}x^n
    =\log\!\left(1+x+\sum_{n\ge 2}\frac{4n}{4n^2-1}a(n)x^n\right).$$
