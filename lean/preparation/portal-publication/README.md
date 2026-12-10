# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kurkov’s periodic boundary recurrence conjecture for the large Schröder numbers

## Original statement

    For a function $f:\mathbb{N}\to\mathbb{N}$, define the array $P_f:\mathbb{N}\times\mathbb{N}\to\mathbb{N}$ by
    $$
    P_f(n,m)=
    \begin{cases}
    1 & n=0,\\
    P_f(n-1,m) & n\ge 1,\ m\le n,\\
    P_f(n,m-1)+P_f(n-1,m+f(m-n)) & n\ge 1,\ m>n.
    \end{cases}
    $$
    Set $f_2(d)=d\bmod 2$ and let $f_3(d)$ be $0$ when $3\mid d$ and $1$ otherwise. Is it true that for every $n\in\mathbb{N}$,
    $$
    P_{f_2}(n+1,n+1)=S_n
    \quad\text{and}\quad
    P_{f_3}(n+1,n+1)=S_n,
    $$
    where $S_n$ is the $n$-th large Schröder number (OEIS A006318)?

## Source or original work

    Mikhail Kurkov, OEIS A376317 (entry dated 22 September 2024). COMMENTS states the two-shift conjecture. The entry heading gives the array recurrence and diagonal indexing.

## Definitions and assumptions

    The natural numbers include $0$. The indexing of the large Schröder numbers is specified by $S_0=1$ and
    $$
    S_{n+1}=S_n+\sum_{k=0}^{n}S_kS_{n-k}\qquad(n\ge 0).
    $$
