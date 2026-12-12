# Numerical guide to the Fourier upper bound

[Paper, Appendices A–C](../paper/main.pdf#page=12) · [Residual calculation](CERTIFICATE.md) · [Eight-letter record](intercept8.json) · [Nine-letter record](intercept9.json)

The auxiliary Fourier calculation resolves the intercept to four decimal places. The main affine theorem and the rate bracket do not depend on this calculation. The complex matrix argument, the strip and the quadrature are **paper proofs**. The real residual inequality used at every node is [formalized in Lean](../Wave/Residual.lean#L167).

## The two bounds

Write $e(u)$ for the number of up steps and $E_d(u,v)$ for the integrated cost in the paper, starting at offset $d$. Fix a suffix of length $n$ and define

$$
B_d(u,v)=2^{-n} e^{-aE_d(u,v)},\qquad
Z(t)=\sum_{d\in\mathbb Z}B_de^{idt},\qquad
W(u,v)=B_{e(v)-e(u)}(u,v).
$$

With normalized phase average denoted by angle brackets, the bracket for the sum of intercepts is

$$
D_n=T_n-S_n\ \le\ b+c\ \le\ F_n=1+S_n-2\langle H(Z(t)/2)\rangle .
$$

The matrix $W$ is the Gram matrix with time-reversed and sign-reversed words. For a prefix Gram matrix conjugated by the diagonal count phases, tensoring with $Z(t)$ and averaging recovers the unrecorded matrix for the longer block. Replacing the symbol by the corresponding conjugate of $W$ gives the recorded matrix. Joint convexity of relative entropy bounds their divergence uniformly in the prefix length. The factor $1$ comes from $2H(Z/2)=H(Z)+\operatorname{tr}Z$ and the unit *mean* trace of $Z$.

[Appendix B](../paper/main.pdf#page=13) proves the additional contraction $F_{n+1}\le\delta_h D_n+q_hF_n$. In particular the upper bounds decrease towards the same limit that the lower bounds approach. The numerical upper bounds below use Appendix A directly. No contraction fit enters the accuracy claim.

## Turning the argument into numbers

At $h=11/20$, set $a=2h^3/3$, $\beta=3a/4$, $s=3\beta/4$ and $J=448$.

| Quantity | How [intercept.py](intercept.py) evaluates it |
|---|---|
| Offset energy | Group by $E_0$ and the absolute value of the sum of count differences at both ends of every step. If the signed sum is $m$, then $E_d=E_0+3nd^2+3dm$. The imaginary part restores the sign of $m$. |
| Tail | Keep $\lvert d\rvert\le n+7$. The rest of each entry of $Y=Z/2$ has modulus at most $e^{-3an\,64}/(2^n(1-e^{-3an}))$. This error is included before accepting the grid rounding. |
| Real coordinates | In paired complement order $Y$ has top blocks $P,Q$ and lower blocks $\bar Q,\bar P$. Conjugation by the unitary in Appendix C gives the real blocks $\Re(P+Q)$, $\Im(Q-P)$, $\Im(P+Q)$ and $\Re(P-Q)$, in row order. The entry error is at most two units of $2^{-69}$. |
| Node entropy | Use the integer norms and [residual enclosure](CERTIFICATE.md) for a matrix of order $2^n$ with trace below one. There are 225 nodes after reflection. Nodes 0 and 224 have weight one and the others have weight two, all divided by 448. |
| Integration | Analyticity and the bound on the logarithm in the closed strip give a mean error at most $8\cdot2^n/(e^{Js}-1)$. The code widens both sides of the mean before using the lower endpoint. |

The check for positive real part on the strip uses Gaussian periodization. The nearest term dominates the sum of all terms beyond $4\pi/3$, while the remaining terms have nonnegative real parts. The convolution then places the spectrum of $Y$ in the open right half of the unit disk. Appendix C details the bounds and the Fourier coefficient estimate. [check_examples.py](../scripts/check_examples.py) also encloses $e^{Js}$ by a rational Taylor polynomial of degree 120 with a geometric bound on the tail.

## Results

| $n$ | Quadrature error at most | Mean of $H(Y)$ in bits | Upper bound on $F_n$ |
|---:|---:|---:|---:|
| 8 | 0.000000001487185 | [2.555996677152346, 2.555996680127678] | 0.861805715039280 |
| 9 | 0.000000002974370 | [2.896532751360079, 2.896532757310287] | 0.861792671573127 |

The displayed mean bounds are rounded after aggregating the nodes. At the final step use the longer, 12-letter block for the lower bounds

$$
b_0=12r_{12}^- - S_{12}^+,\qquad
c_0=T_{12}^- - 12r_{12}^+,\qquad
D_{12}^-=T_{12}^- - S_{12}^+.
$$

The implementation uses the outward-rounded per-sign bounds in [intervals.json](intervals.json). Each can differ from the direct subtraction by one unit in the last decimal place before multiplication by 12. The time bounds use the subtraction directly.

Thus $b_0\le b\le F_n^+-c_0$ and $c_0\le c\le F_n^+-b_0$. The nine-letter computation gives the following outward intervals in bits.

| Quantity | Lower | Upper |
|---|---:|---:|
| $b+c$ | 0.861787156599513 | 0.861792671573127 |
| $b$ | 0.474723628272052 | 0.474732014168806 |
| $c$ | 0.387060657404320 | 0.387069043301074 |

The physical intercept is $-b$. Both choices of $n$ settle its four-place rounding. They share the same code and bound. [Illustration.lean](../Wave/Illustration.lean#L45) proves the arithmetic of the conservative final windows assuming the stated block bounds and the nine-letter upper bound for $b+c$.

## Additional tests

~~~sh
python numeric/check_phases.py
python numeric/check_symbols.py
python numeric/check_envelope.py
~~~

- [check_phases.py](check_phases.py) checks constant terms for 21,520 signed path pairs and 3,840 transformed entries including off-diagonal phases. The comparison uses a 350-bit complex sum, a longer tail and all four terms of the basis change. This detects sign errors that might leave the spectrum unchanged.
- [check_symbols.py](check_symbols.py) works directly with complete complex matrices. It independently checks reversal and all 450 node entropies at lengths eight and nine using floating-point diagonalization. Agreement is diagnostic.
- [check_envelope.py](check_envelope.py) independently compares two forms of the positive kernel, both matrix recursions and the contraction at three step sizes for short words. It reports gaps below floating-point resolution as unresolved.

For a full rerun including new integer products, use [the numerical guide](CERTIFICATE.md).
