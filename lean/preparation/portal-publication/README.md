# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Schulte’s permutation conjecture for the Fibonacci triangle in OEIS A385590

## Original statement

    Let $F$ be the Fibonacci sequence with $F(0)=0$, $F(1)=1$, and $F(j+2)=F(j+1)+F(j)$ for all integers $j\geq 0$. For each integer $n\geq 1$, let $i>1$ be the unique integer with $F(i)\leq n<F(i+1)$. For each integer $k$ with $1\leq k\leq n$, define
    
    $$
    T(n,k)=F(i-1)^2+1-\bigl((i-1)\bmod 2\bigr)
     +(n-F(i))F(i-2)+(k-1)F(i-1).
    $$
    
    The conjecture is that reading the rows in increasing order of $n$, and each row in increasing order of $k$, gives a permutation of the positive integers. In other words, every entry is positive, and for every positive integer $m$ there is exactly one pair $(n,k)$ with $1\leq k\leq n$ and $T(n,k)=m$.

## Source or original work

    Werner Schulte’s OEIS entry A385590, dated July 3, 2025. The Comments field poses the conjecture, the sequence description defines the triangle, and the Example field gives its indexing.

## Definitions and assumptions

    The remainder $\bmod 2$ is the least nonnegative remainder on division by two. Triangle entries are evaluated in the integers.
