# Verification record for v1.0.0

[Main theorem](../Wave/Asymptote.lean#L71) · [Proof map](proof-map.md) · [Public inventory](declarations.tsv) · [Axioms](axioms.txt) · [Replay](replay.txt) · [Arithmetic](examples.txt)

The [analytic result](../paper/main.pdf#page=2) holds at every fixed positive step. Its proof uses no numerical table. The physical overlap, supplementary paper proofs and computer calculations have separate roles, detailed in the [scope statement](../formalization.yaml).

## Lean and the standard-library checks

Use a fresh directory with Git, Lean 4.36.0, Lake and Python 3.11 or newer. With Elan the [toolchain file](../lean-toolchain) selects the version. Mathlib v4.36.0 is locked to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Keep the [manifest](../lake-manifest.json) in place. The cache command downloads third-party build artifacts for this dependency graph.

~~~sh
lake exe cache get
python scripts/verify.py --replay
python scripts/test_validation.py
~~~

The test environment was Windows x86-64 with Lean commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, CPython 3.14.3 and a local copy of pinned third-party checkouts and build caches. The project library was compiled from source. The [driver](../scripts/verify.py) checks compiler selection, the exact Git HEAD and tracked file status of each of the nine packages. This cannot authenticate cached binaries or detect every change in an untracked file.

| Check | Result | Method |
|---|---|---|
| Project | 40 modules including `Wave` | `lake build` with the module system, no implicit parameters and warnings treated as errors |
| Public declarations | 309 theorems and lemmas | [Inventory](../scripts/inventory.py) checks the source layout, import closure, name list, file and line number against [Audit.lean](../Audit.lean) and the index |
| Axiom audit | 304 use all three standard axioms, two use `propext` and `Quot.sound`, three use only `propext` | `lake env lean Audit.lean` runs `#print axioms` on every public item. The third axiom is `Classical.choice`. |
| Kernel replay | 720 logical declarations including 576 theorems with generated and private ones | [Replay.lean](../scripts/Replay.lean) reads the full module data and checks each result is present after replay |
| Independent arithmetic | 21,844 ordered path pairs, 72 residual summaries and 24 block entropy bounds, plus the Fourier records | [check_examples.py](../scripts/check_examples.py) uses integer and rational arithmetic |
| Negative controls | All 17 corrupted inputs rejected in two test groups | [test_validation.py](../scripts/test_validation.py) changes parameters, sector and quadrature data, norm fields, ordering or enclosures |

The source scan rejects proof placeholders, local axioms and native decision shortcuts. The replay checks the actual declarations for local axioms, unexpected unsafe or partial constants and `sorryAx`. Of the 724 raw constants, four are excluded compiler recursion helpers for `count`, `energy`, `halfDistance` and `Bond.area`. They are listed by name in [the transcript](replay.txt). Their logical definitions are replayed.

The replay starts with external imports only and passes the project declarations to `Lean.Kernel.Environment.replay`. It uses Lean's own kernel. An earlier Windows trial of the bundled whole-library checker ended with an access violation. We used the single-process driver here and checked its exit code, output and declaration coverage. The release does not claim independent verification by a second kernel. The driver compares the audit, replay and arithmetic transcripts in normal operation. The maintainer switches `--record` and `--write` regenerate files and should be left off when verifying an existing release.

## Numerical checks

Install [these dependencies](../numeric/requirements.txt) in a Python environment. The tested versions were NumPy 2.4.3 and python-flint 0.9.0 with FLINT 3.6.0.

~~~sh
python -m pip install -r numeric/requirements.txt
python scripts/verify.py --replay --balls
python scripts/recompute.py --out build/first-run
~~~

The optional `--balls` test constructs both full matrices directly through length seven. The full rerun checks them through eight with 320-bit balls, regenerates all 12 length records and both sets of Fourier nodes, then compares 576 corresponding intervals. In a second run on the test machine all three JSON records matched exactly. Different floating-point trial bases can give different widths. The [numerical guide](../numeric/CERTIFICATE.md) explains the integer and ball computations. The [Fourier guide](../numeric/FOURIER.md) explains the additional inputs for the intercepts.

Additional cross-checks can be run separately.

~~~sh
python numeric/check_phases.py
python numeric/check_symbols.py
python numeric/check_envelope.py
python numeric/check_rank.py
~~~

They checked 21,520 exact signed path pairs, 3,840 sampled transformed entries, all 450 independent complex node matrices, two short-block recursions at three step lengths and the two ranks for even lengths 2 through 10 at $a=\ln 2$ modulo $2^{31}-1$. The largest absolute deviation of the floating-point node entropies from the stored interval midpoints was $3.55\times10^{-15}$ bits. These diagnostics do not supply rigorous error bounds. The analytic rank proofs hold at every positive step.

See the [paper build instructions](../paper/README.md) for the figures and TeX source. The [literature search](literature.md) and its rolling-listing script are independent of the build.
