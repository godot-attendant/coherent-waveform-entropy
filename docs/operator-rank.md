# Exact bond dimension must grow

Both real matrix ranks have machine-checked proofs. See [the recorded state](../Wave/Bond.lean) and [the unrecorded state](../Wave/UnmarkedRank.lean). The interpretations in terms of operator Schmidt rank and memory size below are ordinary linear algebra.

**Proposition.** Fix $h>0$. In the chronological tensor product of $2m$ binary word registers, both $G_{2m}$ and $M_{2m}$ have operator Schmidt rank exactly $2m+1$ across the middle cut, for every $m\ge1$.

For an operator $A$, form a matrix with entries

$$
\mathcal R(A)_{(x,y),(u,v)}=A_{xu,yv},
$$

where all four words have length $m$ and juxtaposition means concatenation. The rank of this reshaped matrix is the least number of product terms in $A=\sum_j L_j\otimes R_j$, since reshaping takes each product to an outer product and conversely. This is the operator Schmidt rank.

**Proof.** Put $d=e(x)-e(y)$ and $B_d(u,v)=2^{-m}\exp[-aE_d(u,v)]$, with $e$ the up-step count and $a=2h^3/3$. Splitting the path integral at the cut gives

$$
\begin{aligned}
\mathcal R(G_{2m})_{(x,y),(u,v)}&=G_m(x,y)B_d(u,v),\\
\mathcal R(M_{2m})_{(x,y),(u,v)}&=G_m(x,y)B_d(u,v)\,\mathbf 1_{\{e(v)-e(u)=d\}} .
\end{aligned}
$$

Rows at a given $d$ are proportional in each matrix, yielding the upper bound $2m+1$. For $M_{2m}$ every $d=-m,\ldots,m$ occurs on both sides of the cut. The corresponding rows have disjoint nonempty supports, proving the matching lower bound.

For $G_{2m}$, let $p_j$ be the difference of the up-step counts of $u,v$ through letter $j$, with $p_0=0$. Expanding the segment cost gives

$$
E_d(u,v)=E_0(u,v)+3d\,s(u,v)+3md^2,\qquad
s(u,v)=\sum_{j=1}^m(p_{j-1}+p_j).
$$

Select one prefix pair for each $d$. Choose one identical pair of suffixes. For the remaining pairs, take an all-down word and a word with a single up step, one pair in each order for each position. The resulting $2m+1$ columns have distinct $s$ values $0,\pm1,\pm3,\ldots,\pm(2m-1)$. After removing the positive row factors $G_m(x,y)e^{-3amd^2}$ and column factors $B_0(u,v)$, the square submatrix has entries $z^d$ with $z=e^{-3as(u,v)}$. Multiplying each column by its $z^m$ produces a Vandermonde matrix with distinct positive nodes, so the rank is $2m+1$. This proves the proposition.

**Consequence.** An open-boundary matrix product operator with a bond of size $D$ at this cut has at most $D$ product terms, by summing over that index. Thus $D\ge2m+1$ for an exact representation of either family. A sequential source whose only memory crossing the cut is a $k$-dimensional quantum system has at most $k^2$ such terms, by expanding the memory in matrix units and applying the remaining channel linearly. In that model $k^2\ge2m+1$. For background on reshaping and tensor trains see [Oseledets, *Tensor-Train Decomposition*](https://doi.org/10.1137/090752286).

These lower bounds concern exact representations of the specified matrices in the indicated word ordering. They leave open efficient approximations and other states with the same spectra. In particular, the equality of the nonzero spectra of the signal average and its weighted Gram matrix does not transfer an operator Schmidt rank between their different tensor decompositions.

[An independent modular check](../numeric/check_rank.py) constructs the chronological tensors directly for $a=\ln 2$ and even lengths through 10. All entries are rational with power-of-two denominators. Reduction modulo the prime $2^{31}-1$ tests nonzero minors without floating-point thresholding.
