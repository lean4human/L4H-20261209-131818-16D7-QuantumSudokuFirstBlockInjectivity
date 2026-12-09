# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do first-block probabilities determine a higher-order quantum Sudoku up to unitary equivalence?

## Original statement

    Does there exist an integer $N\ge 3$ with the following property? For any two quantum Sudoku grids $P,Q$ of size $N$, suppose
    $$
    \operatorname{tr}(P_{a,b}P_{r,c})
    =\operatorname{tr}(Q_{a,b}Q_{r,c})
    $$
    for every $1\le a,b\le N$ and every $1\le r,c\le N^2$. Each trace is the probability of the outcome labelled by cell $(a,b)$ when cell $(r,c)$ is measured in the basis of its own grid's first block. Must there be a single unitary $U$ on $\mathbb C^{N^2}$ such that $Q_{r,c}=U P_{r,c}U^*$ for every cell $(r,c)$?

## Source or original work

    Fabio Deelan Cunden, Paolo Facchi, Roberto La Scala, Marilena Ligabò, Karol Życzkowski, Reconstruction and geometry of 4 × 4 quantum Sudoku, arXiv:2611.29420v1 (2026). §9, Question (1), p. 24, the part asking for a higher-order analogue of Theorem 7.2(1). The size-two statement is on p. 15, with the measurement defined by (7.1) on p. 14.

## Definitions and assumptions

    A quantum Sudoku of size $N$ is an $N^2\times N^2$ array of orthogonal rank-one projections on $\mathbb C^{N^2}$. The projections in each row, column and $N\times N$ block sum to the identity. The block indexed by $1\le i,j\le N$ consists of the cells $(N(i-1)+k,N(j-1)+\ell)$ for $1\le k,\ell\le N$. The first block is the upper-left block. The two probability arrays are compared at the same ordered outcome labels and cell labels, and the unitary acts at those same cell labels.
