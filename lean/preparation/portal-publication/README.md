# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can a nonstochastic quantum channel have diamond distance equal to process infidelity?

## Original statement

    Do there exist a positive integer $d$ and a completely positive, trace-preserving complex-linear map $\Phi\colon M_d(\mathbb C)\to M_d(\mathbb C)$ outside the class of stochastic channels such that its diamond distance from the identity equals its process infidelity relative to the identity?

## Source or original work

    Matthew A. Graydon, Joshua Skanes-Norman, and Joel J. Wallman, Designing Stochastic Channels, arXiv preprint 2201.07156v1 (2022). Section Five, pages four and five, first open question in the concluding discussion. See Section Two, page two, Equations Two and Eleven, and Section Three, page three, Equations Eighteen through Twenty-Four.

## Definitions and assumptions

    Complete positivity means that $\Phi\otimes\mathrm{id}_{M_n(\mathbb C)}$ sends every positive semidefinite matrix to a positive semidefinite matrix for each positive integer $n$. Trace preservation means $\operatorname{Tr}(\Phi(X))=\operatorname{Tr}(X)$ for every $X\in M_d(\mathbb C)$.
    
    Let $v=\operatorname{col}(I_d)$ be the vector obtained by stacking the columns of the identity matrix. The normalized Choi matrix is
    $$
    J(\Phi)=\frac{1}{d}(\Phi\otimes\mathrm{id}_{M_d(\mathbb C)})(vv^\dagger).
    $$
    A completely positive, trace-preserving map is stochastic in the sense of the paper if there exists a real $\lambda$ with $0<\lambda\leq 1$ and $J(\Phi)v=\lambda v$.
    
    Write $\mathrm{id}=\mathrm{id}_{M_d(\mathbb C)}$. The diamond distance $r_\diamond$ and the process infidelity $r$ relative to the identity are
    $$
    \begin{aligned}
    r_\diamond(\Phi)&=\tfrac12
      \sup_{\substack{X\in M_{d^2}(\mathbb C)\\ \lVert X\rVert_1\leq 1}}
      \bigl\lVert((\Phi-\mathrm{id})\otimes\mathrm{id})(X)\bigr\rVert_1,\\
    r(\Phi)&=1-F_e(\Phi),\qquad
    F_e(\Phi)=\operatorname{Tr}\bigl(J(\mathrm{id})^\dagger J(\Phi)\bigr).
    \end{aligned}
    $$
    Here $\lVert X\rVert_1$ is the sum of the singular values of $X$. Equivalently, $\lVert X\rVert_1=\sup_{U\ \mathrm{unitary}}\operatorname{Re}\operatorname{Tr}(UX)$, with $U$ of the same size as $X$.
