# Entropy of coherent waveforms with independent binary slopes

[Read the paper (PDF)](paper/main.pdf) · [Main Lean theorem](Wave/Asymptote.lean#L71) · [Proof map](docs/proof-map.md) · [Release v1.0.0](https://github.com/godot-attendant/coherent-waveform-entropy/releases/tag/v1.0.0)

**Does the entropy approach a straight line?** [Han, Chapter 8, printed p. 149](https://arxiv.org/pdf/2612.15710v1#page=159) reports a fit at step length 0.55 and asks this question. For every fixed step length $h>0$ we prove an affine asymptote with a strictly negative intercept and an explicit exponentially decreasing error. The finite increments are strictly increasing. No finite stretch of three consecutive entropies lies exactly on a line.

## What is being measured

A real waveform starts at zero. On each of $n$ intervals of length $h$, its slope is independently $+1$ or $-1$ with equal probability. Every word is kept, whatever its endpoint. Write $S_n$ for the von Neumann entropy in bits of the average coherent state. Give the preparer a second register with mutually orthogonal labels for the final amplitudes. Call the resulting entropy $T_n$.

There are unique constants $0<r<1$ and $b,c>0$ such that

$$
S_n=nr-b+\varepsilon_n,\qquad T_n=nr+c-\eta_n .
$$

Both errors decrease strictly to zero. For $n\ge 1$ their sum is at most $R_h q_h^{n-1}$, with explicit $0<q_h<1$ and $R_h$ given on [page 2](paper/main.pdf#page=2). The record also turns two consecutive lengths into a bound on the infinite-length rate. For $u_n=S_{n+1}-S_n$ and $v_n=T_{n+1}-T_n$,

$$
u_n < u_{n+1} < r < v_{n+1} < v_n .
$$

The [current width](Wave/Sharp.lean#L128) $w_n=v_n-u_n$ bounds the combined error from both sides. We have $w_n<\varepsilon_n+\eta_n<w_n/(1-q_h)$. The rate per unit time is $r/h$.

![Two sides of the entropy-rate bracket converge. Its width falls below 2.4 times ten to the power minus seven bits per sign by length twelve.](docs/rates.svg)

## The example at h = 0.55

| Quantity | Lower bound | Upper bound | Inputs |
|---|---:|---:|---|
| Rate per sign, bits | 0.681064447122102 | 0.681064686365697 | [Lengths 11 and 12](numeric/CERTIFICATE.md) |
| Rate per unit time, bits | 1.238298994767459 | 1.238299429755811 | Same entropies, divided by the exact step |
| Physical intercept, bits | −0.47473202 | −0.47472362 | [Additional Fourier bound](numeric/FOURIER.md) |

The limiting slope and intercept round to 0.68106 and −0.4747. Lengths seven and eight alone settle the four-place rate per unit time, 1.2383. Han's [Lemma 8.3](https://arxiv.org/pdf/2612.15710v1#page=157) already implies existence of a rate by superadditivity. The finite intercept, strict bounds and error estimates require additional arguments.

The [recorded word-space state](Wave/Stationary.lean) is stationary. Across any finite middle block its conditional mutual information is positive for nonempty flanks and has an [exact supremum](Wave/Conditional.lean#L66) approached by long flanks. Both Gram families have [middle-cut rank](docs/operator-rank.md) exactly $2m+1$ at length $2m$.

## Reproduce the checks

Use Git, the [pinned Lean toolchain](lean-toolchain), Lake and Python 3.11 or newer. From a clean checkout, run

~~~sh
lake exe cache get
python scripts/verify.py --replay
python scripts/test_validation.py
~~~

The driver builds the library, audits the public declarations, rechecks project proofs using Lean's kernel, and reconstructs bounds from the stored numerical summaries. See the [verification guide](docs/verification.md) for prerequisites and limits.

For a separate short computation of the rate, install the [numerical dependencies](numeric/requirements.txt) in a Python environment and run

~~~sh
python -m pip install -r numeric/requirements.txt
python numeric/certify.py --h 11/20 --start 7 --stop 8 --out rerun-short.json
python numeric/crosscheck.py rerun-short.json --direct 8
~~~

To regenerate the full block and Fourier tables, run `python scripts/recompute.py --out build/first-run`. This is substantially more expensive. [Paper sources and figures](paper/README.md) have separate build instructions.

## Scope and provenance

- **Lean** proves the analytic results from the integrated real slopes, including spectral statements for kets with the prescribed overlap. It also proves the [residual inequality](Wave/Residual.lean#L167). The main theorem has no numerical premises.
- **Physical and numerical inputs** include the coherent-state overlap law, the paper's complex Fourier argument and the external interval calculations. [The decimal corollaries](Wave/Illustration.lean) have explicit hypotheses. The step, prior and waveform class are fixed. The unrestricted capacity constant remains open here.
- **Research status** is an AI-assisted preprint with no independent peer review. The [search record](docs/literature.md) documents the prior work checked and the limits of any priority inference. OpenAI Codex assisted with derivations, formalization, calculations, literature review and writing. `godot-attendant` identifies the publishing account.

[Citation](CITATION.cff) · [Formalization metadata](formalization.yaml) · [Source register](docs/references.tsv) · [Axiom report](docs/axioms.txt) · [Kernel replay](docs/replay.txt)
