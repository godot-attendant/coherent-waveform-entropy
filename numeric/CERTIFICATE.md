# Numerical enclosures at h = 11/20

[Paper, Sections 9–10](../paper/main.pdf#page=10) · [Finite block data](intervals.json) · [Fourier supplement](FOURIER.md) · [Proof map](../docs/proof-map.md)

The analytic theorem holds at every fixed $h>0$ without numerical assumptions. Here the step is the **exact rational** $11/20$. A single rate bound uses four one-sided estimates at consecutive word lengths. The saved files give outward enclosures and integer norm summaries. The large trial bases are regenerated from the problem data when needed.

## Two ways to check the reported rate

Install the numerical dependencies in a separate Python environment. Run all commands from the repository root.

~~~sh
python -m pip install -r numeric/requirements.txt
python numeric/certify.py --h 11/20 --start 7 --stop 8 --out rerun-short.json
python numeric/crosscheck.py rerun-short.json --direct 8
~~~

1. The first calculation after installation proposes trial eigenvectors and validates them by integer matrix products. Lengths seven and eight alone give $1.23826426<r/h<1.23832504$. The entire interval rounds to 1.2383 at four places.
2. The last command uses an independent construction of both full matrices and their interval eigenvalues. It takes the two stored enclosures as comparison targets only. It bypasses the symmetry sectors, proposed vectors and their residuals.

To rebuild the release data including the intercepts, choose a new output folder.

~~~sh
python scripts/recompute.py --out build/first-run
python scripts/recompute.py --check-only --out build/first-run
~~~

The first command regenerates all three JSON files, runs the direct check through length eight, carries out rational checks and compares 576 corresponding entropy, rate and intercept intervals to this release. The second command is useful for inspecting an existing rerun. You can also run the generators separately.

~~~sh
python numeric/certify.py --h 11/20 --start 1 --stop 12 --out rerun.json
python numeric/crosscheck.py rerun.json --direct 8
python numeric/intercept.py --n 8 --blocks rerun.json --out rerun-b8.json
python numeric/intercept.py --n 9 --blocks rerun.json --out rerun-b9.json
~~~

The cost grows rapidly with word length. A 12-letter unrecorded problem has order 4096 before symmetry reduction. Different numerical libraries may propose different trial bases. The checks work with the actual residuals, so small changes in the last displayed digits of an enclosure are possible.

## What is computed

For a pair of words let $p,q$ be the differences of their up-step counts immediately before and after a segment. The integral in [Physical.lean](../Wave/Physical.lean) gives $a=2h^3/3$ and the weighted entries

$$
G_{ij}=2^{-n}\exp(-a E_{ij}),\qquad
4E_{ij}=\sum_{\mathrm{segments}}\big(3(p+q)^2+(p-q)^2\big).
$$

[certify.py](certify.py) computes $4E$ from integer inner products, checks divisibility by four and evaluates the exponential via a lookup table. For $n\le14$, the count features have magnitude at most $2n$. The squared norms, weighted dot products and distances are bounded by $16n^3$ in these units. Entry numerators use Python integers when the sum of two entries could exceed the signed 64-bit range.

The global complement of the bits preserves all distances. In paired word order, $G$ has diagonal blocks $A$ and off-diagonal blocks $B$. Its two real sectors are $A+B$ and $A-B$. The recorded matrix $M$ sets entries with unequal final counts to zero. Its sector for count $k$ has size $\binom nk$ and the same spectrum as the sector for $n-k$. The middle sector at even length occurs once. Each block retains its original normalization, and all have trace at most one.

## Integer residuals and real balls

The grid denominators are $s=2^{69}$ for entries and trial eigenvalues, and $t=2^{60}$ for trial vectors. [Arb](https://flintlib.org/doc/algorithms/ball-arithmetic/overview.html) uses 192-bit working precision for the main calculation. Let $A$ denote a true sector of order $d$ and let $B$ be an integer matrix. Each entry of $B/s$ is within one grid unit of the corresponding entry of $A$, or two units for the sum or difference of two rounded entries. Thus $\lVert A-B/s\rVert_F\le e$ with $e=d/s$ or $2d/s$.

NumPy proposes $Q=Q_0/t$ and $y_j=m_j/s$ with $1\le m_j\le s$. The proposal is rounded and clipped first, then its residual is computed. The following three stored integers come from FLINT integer products and unbounded integer summation.

| Field | Value |
|---|---|
| `normQ2` | $\mathrm{tr}(Q_0^\top Q_0)$ |
| `orth2` | $\lVert Q_0^\top Q_0-t^2I\rVert_F^2$ |
| `resid2` | $\lVert BQ_0-Q_0\operatorname{diag}(m)\rVert_F^2$ |

Use $p=\sqrt{\mathrm{normQ2}}/t$, $\xi=\sqrt{\mathrm{orth2}}/t^2$ and $R=\sqrt{\mathrm{resid2}}/(st)+ep$. Write $H_y=-\sum_j y_j\ln y_j$ and $\Delta=(\ln s)pR$. The [residual theorem](../Wave/Residual.lean#L167) in natural units, converted to bits, gives

$$
\frac{(1-\xi)H_y-\Delta}{(1+\xi)\ln 2}
\le H(A)\le
\frac{(1+\xi)H_y+\Delta}{(1-\xi)\ln 2}.
$$

The lower cutoff applies to the **proposed values** only. The true eigenvalues can lie closer to zero. The proof uses a secant inequality and both row and column sums of squared basis overlaps. The code checks $\xi<1/2$ before division. The hypotheses used to apply the theorem, the sector reductions and all FLINT computations are external to Lean.

The JSON field `trial_bits` encloses $H_y/\ln2$. The field `bits` encloses the true block entropy. The aggregate entropies are evaluated before printing the individual intervals to 15 decimal places. Summing already rounded sub-blocks can give a slightly wider interval. [check_examples.py](../scripts/check_examples.py) uses rational upper square roots and outward rounding to reconstruct these calculations conservatively, using stored norm integers and trial entropy enclosures. It cannot verify the integer products without regenerating the trial bases.

## From two lengths to the infinite-length quantities

| Length | Lower $S_N$ | Upper $S_N$ | Lower $T_N$ | Upper $T_N$ |
|---:|---:|---:|---:|---:|
| 11 | 7.016985290055660 | 7.016985290060587 | 7.878772207431299 | 7.878772207433635 |
| 12 | 7.698049737182690 | 7.698049737193171 | 8.559836893792685 | 8.559836893796995 |

The outer bracket is $S_{12}^- - S_{11}^+ \le r \le T_{12}^+-T_{11}^-$. Convert the four displayed endpoints directly to obtain the time bound, before any further rounding of the per-sign endpoints.

| Quantity | Lower | Upper |
|---|---:|---:|
| Bits per sign | 0.681064447122102 | 0.681064686365697 |
| Bits per unit time | 1.238298994767459 | 1.238299429755811 |

The same table implies $b\ge 12r-S_{12}$, $c\ge T_{12}-12r$ and $b+c\ge T_{12}-S_{12}$. Combine these with the separate [Fourier upper bound](FOURIER.md) for the intercepts. [Illustration.lean](../Wave/Illustration.lean) states exactly which inequalities are assumed for each numerical corollary.

## Independent checks and their limits

[crosscheck.py](crosscheck.py) uses actual slopes $\pm1$. For initial separation $zh$ and slope difference $d$, it integrates each segment as $h^3(3z^2+3zd+d^2)/6$ and advances $z$ by $d$. It constructs full matrices through length eight, adding a nonnegative diagonal with spectral norm at most $2^{-110}$ to separate exact multiplicities. The calculation uses 320-bit [interval eigenvalues](https://python-flint.readthedocs.io/en/latest/acb_mat.html) and widens each real interval by $2^{-110}$ on both sides using [Weyl's inequality](https://nhigham.com/2021/03/09/eigenvalue-inequalities-for-hermitian-matrices/). It checks positivity and trace before computing entropy. All 16 full-matrix entropy intervals were contained in the corresponding sector enclosures.

The comparisons support the implementation and its normalization. The large-block estimates still rely on integer products, real-ball arithmetic, the correctness of the scripts and the stated mathematical reductions. No empirical fit, assumed floating-point accuracy or inferred asymptotic decay rate is used as a bound.
