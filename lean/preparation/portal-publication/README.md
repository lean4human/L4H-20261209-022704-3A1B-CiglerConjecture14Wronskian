# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cigler’s Conjecture 1.4 on the Wronskian formula for shift-two Motzkin Hankel determinants

## Original statement

    For every such $k,n$, prove both equalities in the following polynomial identity in $\mathbb Z[t]$.
    
    $$
    (-1)^{\binom{k+1}{2}n+\binom{k}{2}}\,
    d_2^{(k)}\bigl((k+1)n+k,t\bigr)
    =
    L_{k+1}'(t)\sum_{j=0}^{n}\bigl(F_j^{(k)}(t)\bigr)^2
    =
    \det\begin{pmatrix}
    F_n^{(k)}(t) & (F_n^{(k)})'(t) \\
    F_{n+1}^{(k)}(t) & (F_{n+1}^{(k)})'(t)
    \end{pmatrix}.
    $$

## Source or original work

    Johann Cigler, Some remarks and conjectures about Hankel determinants of polynomials which are related to Motzkin paths, arXiv:2204.09910v4 (2022). DOI 10.48550/arXiv.2204.09910. §1, p. 8, Conjecture 1.4, the third line of equation (1.33).

## Definitions and assumptions

    Let $k\ge 1$ and $n\ge 0$ be integers, and let $t$ be an indeterminate over $\mathbb Z$. Let $M_{r,k}(t)$ be the sum of the weights of Motzkin paths from $(0,0)$ to $(r,k)$ that stay at nonnegative height. Up-steps $(1,1)$ and down-steps $(1,-1)$ have weight $1$, and horizontal steps $(1,0)$ have weight $t$ at every height. A path's weight is the product of its step weights, with the empty path of weight $1$. Define
    $$
    d_2^{(k)}(N,t)=\det\bigl(M_{2+i+j,k}(t)\bigr)_{0\le i,j<N},
    $$
    with the empty determinant equal to $1$. Use the Lucas polynomials $L_0(t)=2$, $L_1(t)=t$ and $L_{r+2}(t)=tL_{r+1}(t)-L_r(t)$ for $r\ge0$. Set $F_{-1}^{(k)}(t)=0$, $F_0^{(k)}(t)=1$ and
    $$
    F_{r+1}^{(k)}(t)=L_{k+1}(t)F_r^{(k)}(t)-F_{r-1}^{(k)}(t)\qquad(r\ge0).
    $$
    Primes denote formal derivatives with respect to $t$.
