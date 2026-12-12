module

public import Wave.Asymptote
public import Wave.Record
public import Wave.UnmarkedRank
public import Wave.Conditional
public import Wave.Sharp
public import Wave.Residual
public import Wave.Illustration

/-!
# Fixed-step binary coherent waveforms

The combined result is `Wave.waveform_theorem`.
The core asymptotic theorem is `Wave.affine_entropy`.
The quantitative strengthening is `Wave.exponential_affine`.
The strict finite-length bounds are `Wave.strict_bracket` and `Wave.adaptive_tail`.
The physical spectra are `Wave.Ensemble.uniform_spectrum` and `Wave.Ensemble.recorded_spectrum`.
The auxiliary chain bounds are `Wave.recordCMI_lub`, `Wave.recordCMI_exp`,
`Wave.recordCMI_lt` and `Wave.recordCMI_zero_iff`.
The central ranks are `Wave.Bond.marked_rank` and `Wave.Bond.unmarked_rank`.
The numerical error estimate is `Wave.Residual.enclosure`.
The decimal corollaries in Wave.Illustration explicitly take finite block
inequalities as hypotheses. The last also assumes a Fourier upper bound.
The analytic results do not use the decimal corollaries.
-/
