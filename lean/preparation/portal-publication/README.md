# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mao’s Foatic Homomesy, Table 4 row 11, rotation–rotation telescoping identity

## Original statement

    Write each cycle of $\pi$ with its largest label first, include fixed points as singleton cycles, and order the cycles by increasing largest label. The Foata bijection $F$ erases the parentheses. Its inverse cuts a one-line word immediately before each left-to-right maximum.
    
    Put $q(i)=n+1-i$ and let $Q^2(\sigma)=q\circ\sigma\circ q$ reverse the positions and complement the values in one-line notation. The action is $\tau=Q^2\circ F^{-1}\circ Q^2\circ F$.
    
    Let $\operatorname{exc}(\sigma)=\#\{i\in[n]:\sigma(i)>i\}$ and $\operatorname{wexc}(\sigma)=\#\{i\in[n]:\sigma(i)\ge i\}$. Table 4, row 11 proposes the following pointwise identity with $f(\sigma)=\operatorname{exc}(\sigma)$ for every $n\ge 0$ and every $\pi\in S_n$.
    
    $$
    \operatorname{wexc}(\pi)+\operatorname{exc}(\pi)
    = f(\pi)-f(\tau(\pi))+n
    $$

## Source or original work

    Peter Mao, Foatic Homomesy, arXiv:2610.40882v1 (2026). Section 7, Table 4, row 11 and caption, printed and PDF p. 36. The list is introduced on p. 35. Definitions 2.2–2.7 and 2.9–2.11 specify the objects and composition.

## Definitions and assumptions

    Let $n$ be a nonnegative integer, $[n]=\{1,\dots,n\}$ and $\pi$ an arbitrary permutation of $[n]$. For $n=0$ the word and the cycle decomposition are empty.
