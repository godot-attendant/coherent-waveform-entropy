module

public import Wave.Result

@[expose] public section

noncomputable section
open Matrix
open scoped Kronecker MatrixOrder

namespace Wave

/-! Conditional decimal corollary. The hypotheses below are exactly the
one-sided bounds from the block table and, for the last result, a Fourier bound. Lean checks their implication,
not the large FLINT computations. No other module depends on this corollary. -/

theorem example_rate_given_blocks
    (s11 : bits (11/20) 11 ≤ 7.016985290060587)
    (s12 : 7.698049737182690 ≤ bits (11/20) 12)
    (t11 : 7.878772207431299 ≤ recordedBits (11/20) 11)
    (t12 : recordedBits (11/20) 12 ≤ 8.559836893796995) :
    0.681064447122102 ≤ r (11/20) ∧ r (11/20) ≤ 0.681064686365697 ∧
    1.238298994767459 ≤ r (11/20) / (11/20) ∧
    r (11/20) / (11/20) ≤ 1.238299429755811 := by
  have h := increment_bounds (show (0:ℝ) < 11/20 by norm_num) 11
  rw [show 11+1 = (12:ℕ) from rfl] at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h.1, h.2]

theorem example_intercepts_given_blocks
    (s11 : bits (11/20) 11 ≤ 7.016985290060587)
    (s12 : 7.698049737182690 ≤ bits (11/20) 12)
    (t11 : 7.878772207431299 ≤ recordedBits (11/20) 11)
    (t12 : recordedBits (11/20) 12 ≤ 8.559836893796995)
    (s12' : bits (11/20) 12 ≤ 7.698049737193171)
    (t12' : 8.559836893792685 ≤ recordedBits (11/20) 12) :
    0.474723628272053 ≤ b (11/20) ∧ 0.387060657404321 ≤ c (11/20) ∧
      0.861787156599514 ≤ b (11/20) + c (11/20) := by
  have ht := example_rate_given_blocks s11 s12 t11 t12
  have he := finite_envelope (show (0:ℝ) < 11/20 by norm_num) 12
  norm_num only [Nat.cast_ofNat] at he
  refine ⟨?_, ?_, ?_⟩ <;> linarith [he.1, he.2.2.2, ht.1, ht.2.1]

/-- Four-place rounding at the step used in the motivating fit. The extra
hypothesis on the sum of intercepts is an external Fourier upper bound. -/
theorem example_window_given_gap
    (s11 : bits (11/20) 11 ≤ 7.016985290060587)
    (s12 : 7.698049737182690 ≤ bits (11/20) 12)
    (t11 : 7.878772207431299 ≤ recordedBits (11/20) 11)
    (t12 : recordedBits (11/20) 12 ≤ 8.559836893796995)
    (s12' : bits (11/20) 12 ≤ 7.698049737193171)
    (t12' : 8.559836893792685 ≤ recordedBits (11/20) 12)
    (gap : b (11/20) + c (11/20) ≤ 0.861792671573127) :
    1.23829899 < r (11/20) / (11/20) ∧
    r (11/20) / (11/20) < 1.23829943 ∧
    -0.47473202 < -b (11/20) ∧ -b (11/20) < -0.47472362 ∧
    0.38706065 < c (11/20) ∧ c (11/20) < 0.38706905 := by
  obtain ⟨_, _, hl, hu⟩ := example_rate_given_blocks s11 s12 t11 t12
  obtain ⟨hb, hc, _⟩ := example_intercepts_given_blocks s11 s12 t11 t12 s12' t12'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith


end Wave
