# Literature review and scope of the result

**Search cutoff · 12 December 2026 UTC.** We found an explicit question and a finite numerical fit in [Mingyang Han, arXiv:2612.15710v1](https://arxiv.org/abs/2612.15710v1). In the public sources checked, we found no proof for this same ensemble that the von Neumann entropy has a finite intercept, or that the error is exponentially small. The source had been posted only three days earlier. Unindexed work, private work and concurrent proofs remain possible. This review makes no claim of priority.

[Companion paper](../paper/main.pdf) · [Proof map](proof-map.md) · [Source register](references.tsv) · [Screening counts](screen/listing_counts.json) · [Screened records](screen/listing_index.tsv)

## What Han had already established

The primary source is *Physical Transport, Information and Resource Limits*, Chapter 8. Its title page gives the author’s name as Mingyang Han. The v1 submission time is 9 December 2026 at 19:23:04 UTC. The [versioned PDF](https://arxiv.org/pdf/2612.15710v1) checked for this review has SHA-256 `2663daec752098dbdccca3c1ceb5d0f53051f3ebbe3028761136c1cc352a4b1c`. All claims about Han refer to this version.

| Location in v1 | Existing result or question | Relevance |
|---|---|---|
| [Printed p. 147, PDF p. 157](https://arxiv.org/pdf/2612.15710v1#page=157) | Lemma 8.3 gives superadditivity for independently concatenated free-endpoint ensembles with the required displacement. Theorem 8.4 concerns optimized capacity. | Applying the lemma to independent fair signs gives $S_{m+n}\ge S_m+S_n$. Since $S_n\le n$, Fekete’s lemma already yields a limiting rate. |
| [Printed p. 148, PDF p. 158](https://arxiv.org/pdf/2612.15710v1#page=158) | Table 8.1 requires return to zero. Table 8.2 admits free endpoints, with separate uniform and optimized weights. | Our ensemble consists of every sign word with its original uniform probability. The auxiliary endpoint register retains all words. |
| [Printed p. 149, PDF p. 159](https://arxiv.org/pdf/2612.15710v1#page=159) | Observation 1 gives the fit $0.68106\,n-0.4747$ for $6\le n\le12$ at $h=0.55$. The paragraph before Section 8.2 asks whether an affine asymptote holds. | This is the selected question. Observations 2 and 3 concern Rényi entropies and optimized ensembles, respectively. |

A limit for $S_n/n$ leaves room for a diverging sublinear correction. Even superadditivity permits this. For example, $s_n=n-\log_2(n+1)$ is superadditive because $(m+1)(n+1)\ge m+n+1$, yet $s_n-n$ tends to minus infinity. The extra task is to bound the correction and prove convergence to a constant.

The [main theorem](../Wave/Asymptote.lean) fixes **every** $h>0$ separately and takes $n$ to infinity. It gives a strictly negative intercept for the physical entropy, two-sided rate bounds from consecutive lengths and an explicit geometric tail. The [numerical example](../numeric/intervals.json) treats one fixed step. There is no optimization over step length, prior distribution or general waveform, so the exact capacity constant $c_*$ remains outside the result.

## Closest comparisons

### Stationary blocks and excess entropy

[Gier and Crutchfield](https://www.mdpi.com/1099-4300/27/6/599) study stationary sequences of separable qudits. Their Figure 2 and discussion of finite excess entropy explain when an offset has an information-theoretic interpretation. The physical sequence here begins at a fixed amplitude. Stationary block entropies would satisfy $S_2\le 2S_1$ by subadditivity. Our [strict inequality](../Wave/StrictBounds.lean) runs in the other direction.

The auxiliary matrix $M_n$ does have a stationary interpretation on the word space. Tracing out the first bit sets the difference at the first cut to zero. Tracing out the last bit forces the difference immediately before it to be zero, since the total counts must agree. Each operation gives $M_{n-1}$ after the two identical bit contributions are summed. This explains the decreasing increments of $T_n$. The proof still needs a uniform bound relating this family to the original $G_n$, whose entropy has the opposite curvature.

### Twirling and the cost of a record

With $U(t)|x\rangle=e^{it e(x)}|x\rangle$, averaging $U(t)^*G_nU(t)$ over one period removes exactly the entries between different counts. Thus $D_n=T_n-S_n$ is the relative entropy of asymmetry for a circle action on the word space. The entropy identity for a group average or a unital idempotent channel is established in [Gour, Marvian and Spekkens, Proposition 2 and Theorem 3](https://arxiv.org/pdf/0901.0943v2#page=3). Applying that identity alone does not bound the cost uniformly as the number of count labels grows. The [Gaussian matrix comparison](../Wave/Boundary.lean) uses distinct integer endpoints before pulling the bound back to the full set of words.

### Memory, contraction and optical signals

| Earlier work | Shared idea | Additional step needed here |
|---|---|---|
| [Chen, Kato and Brandão, Proposition III.2](https://arxiv.org/pdf/2010.14682v3#page=15) | A fixed-output component of a channel contracts conditional mutual information. | The component in the direct proof retains the pinched prefix. Its weight must be uniform over the growing range of integer counts, and the remaining cost must reduce to $D_n$. |
| [Svetlichnyy and Kennedy](https://arxiv.org/abs/2210.09387v1) and [Svetlichnyy, Mittal and Kennedy](https://arxiv.org/abs/2211.06794v2) | Exponential decay across a buffer in purely generated finitely correlated or uniform matrix product states. | The direct encoding has $n+1$ possible integer counts. The [middle-cut rank](operator-rank.md) excludes a fixed bond dimension for exact representations on the ordered word registers. |
| [Jarzyna, Banaszek and Demkowicz-Dobrzański](https://arxiv.org/pdf/1307.6871v2#page=7) and [Wiseman](https://arxiv.org/pdf/2512.01230v3#page=1) | Optical entropy, coherence and diffusion. | The optical bins use independent phase increments. In our auxiliary qubit representation these increments are correlated. The laser-beam calculation uses Rényi entropy of order two. |
| [D’Arrigo, Benenti and Falci](https://arxiv.org/abs/quant-ph/0703014v3) and [Konno and Segawa](https://arxiv.org/abs/1202.1376v1) | Correlated dephasing and matrices indexed by pairs of paths. | A channel capacity optimized over inputs and a quantum-walk history matrix have different definitions from the overlap of two real coherent waveforms. |

The relative entropy inequalities are established tools. See [Ruskai’s review](https://arxiv.org/abs/quant-ph/0205064v2), [Watrous, Corollary 5.33](https://cs.uwaterloo.ca/~watrous/TQI/TQI.5.pdf#page=30) and [Frenkel’s integral approach](https://arxiv.org/abs/2208.12194v4). The positive-matrix version matters for the Fourier argument because individual symbols can have trace different from one. The formalization proves the real-matrix inequalities used in the main theorem. The [source register](references.tsv) records which texts were read at abstract level, which passages were inspected, and which numerical methods have external dependencies. Related journal DOIs are bibliographic cross-references. Comparisons linked to arXiv refer to the specified preprint versions.

## How we looked for a prior solution

The targeted search used general web search, arXiv literature search, citation metadata and indexed code or problem pages. The following queries are representative. Search rankings and coverage change.

| Route | Terms and checks | Outcome at the cutoff |
|---|---|---|
| Direct identifiers | `"2612.15710" entropy proof`, the arXiv DOI, Han’s name, the exact title, corrections and revisions | The primary paper, mirrors and listing records accounted for the relevant exact hits. |
| Wording and constants | `"independent sign process" waveform entropy`, `"asymptotically affine" coherent word entropy`, `"0.68106" "0.4747" "1.2383"`, plus Chinese equivalents for slope-constrained coherent waveforms and entropy rate | No separate analytic solution was identified. |
| Equivalent or adjacent formulations | Integrated random walk, binary slopes, derivative constraints, Gram matrices, Gaussian dephasing, phase diffusion, twirling, relative entropy of asymmetry, excess entropy, conditional mutual information and channels with a forgetful component | These led to the comparisons above. We looked for the initial condition, weighting, overlap kernel and finite offset, even when the authors used different terminology. |
| Preprint and citation indexes | [OpenAlex](https://api.openalex.org/works/W7250277645) and [DataCite](https://api.datacite.org/dois/10.48550/arXiv.2612.15710) each reported zero citations. The first six Crossref title hits did not match the problem. | Citation counts have little power so soon after posting. Semantic Scholar rate-limited the request. OpenAIRE returned no DOI match. INSPIRE returned a missing record and an unrelated citation search. These failures provide no evidence of absence. |
| Code and problem sites | GitHub file, issue and README searches, plus site-restricted queries for MathOverflow, Zenodo, OSF, IRSI, trureturing and Open Quantum Problems | The first eight GitHub file hits for the identifier were listing or data files. The exact question phrase in code and the identifier in public issues and README searches gave no matching result in the accessible index. |

We excluded later-dated aggregation pages from the evidence for this cutoff. A future review should repeat the identifier and citation searches, check for later versions and inspect any alternate formulation that might cover this ensemble.

## How we selected the question

We screened the arXiv daily listings dated **11 December 2026**, including cross-listings and replacements. The ten lists yielded 755 entries and 597 unique identifiers with abstracts. Excluding records found solely in `math.CO` leaves 485. An abstract keyword filter flagged 57 of the 597 identifiers, including Han’s. The filter is a discovery aid. A match can announce a solution, and an abstract can omit an open problem that appears in the text. We used the screen to select papers for closer reading.

| Category | Entries | Category | Entries |
|---|---:|---|---:|
| [quant-ph](https://arxiv.org/list/quant-ph/2026-12) | 176 | [math-ph](https://arxiv.org/list/math-ph/2026-12) | 69 |
| [cond-mat.stat-mech](https://arxiv.org/list/cond-mat.stat-mech/2026-12) | 48 | [hep-th](https://arxiv.org/list/hep-th/2026-12) | 107 |
| [gr-qc](https://arxiv.org/list/gr-qc/2026-12) | 83 | [cond-mat.str-el](https://arxiv.org/list/cond-mat.str-el/2026-12) | 43 |
| [cond-mat.quant-gas](https://arxiv.org/list/cond-mat.quant-gas/2026-12) | 16 | [hep-ph](https://arxiv.org/list/hep-ph/2026-12) | 94 |
| [nlin.SI](https://arxiv.org/list/nlin.SI/2026-12) | 3 | [math.CO](https://arxiv.org/list/math.CO/2026-12) | 116 |

The [screening script](../scripts/listings.py) uses `lxml` and reads rolling `/new` pages. The [page hashes and filter](screen/listing_counts.json) and [deduplicated index](screen/listing_index.tsv) identify the sample. The category links lead to month archives. A fresh online run will sample a different day.

### Other questions considered

This shortlist also includes work located outside the daily listings. We favored a question with explicit hypotheses, a checkable distinction from earlier results and a direct path from the physical model to finite matrices. The table describes why we passed over each candidate. It gives no blanket judgment on present open status.

| Candidate | Selection decision |
|---|---|
| [Han’s opaque-limit conjecture 4.31](https://arxiv.org/pdf/2612.15710v1#page=101), [optimal waveform process](https://arxiv.org/pdf/2612.15710v1#page=159) and [power exponent under fixed loss](https://arxiv.org/pdf/2612.15710v1#page=170) | These require control of three-dimensional media, an unrestricted optimization or a larger class of quantum resources. |
| [Long-range random-field Ising theory](https://arxiv.org/abs/2612.15684v1) and [Bethe equations for non-simply-laced gauge algebras](https://arxiv.org/abs/2612.11902v2) | Second-order perturbative agreement and selected low ranks leave substantial obstacles to a uniform theorem. |
| [Covariant holographic entropy graphs](https://arxiv.org/abs/2602.04888v2) | Removing a geometric hypothesis requires control of the arrangement of extremal surfaces. |
| [Graph-state verification](https://arxiv.org/pdf/2612.17315v1#page=5) | An efficient worst-case construction with a fixed gap above one half is stronger than an existence proof or a typical-graph result. |
| [Permutation-invariant codes](https://arxiv.org/abs/2603.10981v1), [problem A41](https://openquantumproblems.com/p/A41) and [Zhang’s dated certificates](https://yuxuanzhang1995.github.io/agentic-research/finite-certificates-symmetric-quantum-codes/) | Substantial recent work on finite instances raises a risk of duplicating a certificate. |
| [Noisy fermion slow modes](https://arxiv.org/pdf/2612.16447v1#page=3) | The [appendix](https://arxiv.org/pdf/2612.16447v1#page=8) and [supplement S7](https://arxiv.org/pdf/2612.16447v1#page=16) already address the general structure. The exact remaining gap was unclear. |
| [Four-dimensional Yang–Mills mass gap](https://www.claymath.org/millennium/yang-mills-the-maths-gap/) | The field construction itself lies far beyond a finite-matrix verification. |
| [Stabilizer multi-entropy](https://arxiv.org/abs/2607.06050v2) | We found a [five-party counterexample report](https://irsi.ai/notes/five-party-stabilizer-counterexample/) and a [four-party proof report](https://www.trureturing.org/research/akella-2026-stabilizer-multi-entropy-n3-collapse/). We did not independently audit those projects. A [Gaussian-state theorem](https://arxiv.org/abs/2612.15680v1) covers a different class. |
| [Single-particle coherence witness](https://arxiv.org/abs/2612.15921v1) and [quantum sharp Young inequality](https://arxiv.org/abs/2612.16469v1) | These preprints already report proofs in the respective regimes considered. We excluded those targets to avoid overlap. |
