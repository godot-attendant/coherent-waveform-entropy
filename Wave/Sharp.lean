module

public import Wave.Conditional
public import Wave.StrictSteps
public import Wave.StepGain

@[expose] public section

noncomputable section
open Filter Topology

namespace Wave

/-! Strict rate bounds at each finite length and a bound on the entire
remaining error in terms of an observed interval width. -/

variable {h : ℝ}

/-- The unrecorded increment gains at least a fixed fraction of the
remaining bracket. The recorded increment decreases strictly. -/
theorem step_control (hh : 0 < h) (n : ℕ) :
    inc (bits h) n < inc (recordedBits h) n ∧
    inc (bits h) n + (1 - decay h) * (inc (recordedBits h) n - inc (bits h) n)
      ≤ inc (bits h) (n+1) ∧
    inc (recordedBits h) (n+1) < inc (recordedBits h) n := by
  have ha := strength_pos hh
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ks (j : ℕ) : inc (bits h) j = inc (S (strength h)) j / Real.log 2 := by
    rw [inc, inc, bits_eq, bits_eq, sub_div]
  have kt (j : ℕ) : inc (recordedBits h) j = inc (T (strength h)) j / Real.log 2 := by
    rw [inc, inc, recorded_eq, recorded_eq, sub_div]
  rw [ks, ks, kt, kt, decay, sub_sub_cancel, ← sub_div, ← mul_div_assoc, ← add_div]
  exact ⟨div_lt_div_of_pos_right (inc_order_strict ha n) hl,
         div_le_div_of_nonneg_right (step_gain ha n) hl.le,
         div_lt_div_of_pos_right (inc_T_strict ha n) hl⟩

/-- Width of the consecutive-block interval for the rate in bits per sign. -/
def width (h : ℝ) (n : ℕ) := inc (recordedBits h) n - inc (bits h) n

/-- Joint distance from the two limiting lines, in bits. -/
def tailGap (h : ℝ) (n : ℕ) := b h + c h - (recordedBits h n - bits h n)

theorem strict_increments (hh : 0 < h) (n : ℕ) :
    inc (bits h) n < inc (bits h) (n+1) ∧ inc (recordedBits h) (n+1) < inc (recordedBits h) n := by
  obtain ⟨hw, hg, hv⟩ := step_control hh n
  have hpos := mul_pos (sub_pos.mpr (decay_range hh).2) (sub_pos.mpr hw)
  exact ⟨lt_of_lt_of_le (lt_add_of_pos_right _ hpos) hg, hv⟩

/-- No finite positive length is an exact rate certificate by equality of increments. -/
theorem strict_bracket (hh : 0 < h) (n : ℕ) :
    inc (bits h) n < r h ∧ r h < inc (recordedBits h) n := by
  obtain ⟨hu,hv⟩ := strict_increments hh n
  obtain ⟨hl,hr⟩ := increment_bounds hh (n+1)
  exact ⟨hu.trans_le hl, lt_of_le_of_lt hr hv⟩

theorem strict_errors (hh : 0 < h) (n : ℕ) :
    0 < bits h n - ((n:ℝ) * r h - b h) ∧ 0 < upperError h n := by
  obtain ⟨hl,hr⟩ := strict_bracket hh n
  have h₁ := (finite_envelope hh (n+1)).1
  have h₂ := (finite_envelope hh (n+1)).2.2.2
  rw [Nat.cast_succ] at h₁ h₂
  unfold inc at hl hr
  unfold upperError
  constructor <;> linarith

theorem strict_error_steps (hh : 0 < h) :
    StrictAnti (fun n : ℕ => bits h n - ((n:ℝ) * r h - b h)) ∧ StrictAnti (upperError h) := by
  constructor
  · apply strictAnti_nat_of_succ_lt
    intro n
    have h₁ := (strict_bracket hh n).1
    rw [inc] at h₁
    rw [Nat.cast_succ]
    linarith
  · apply strictAnti_nat_of_succ_lt
    intro n
    have h₂ := (strict_bracket hh n).2
    rw [inc] at h₂
    simp only [upperError, Nat.cast_succ]
    linarith

theorem width_contracts (hh : 0 < h) (n : ℕ) :
    0 < width h n ∧ width h (n+1) < decay h * width h n := by
  obtain ⟨hw, hg, hv⟩ := step_control hh n
  unfold width
  exact ⟨sub_pos.mpr hw, by linarith⟩

theorem tail_identity (h : ℝ) (n : ℕ) :
    tailGap h n = (bits h n - ((n:ℝ)*r h - b h)) + upperError h n := by
  unfold tailGap upperError
  ring

theorem tail_step (h : ℝ) (n : ℕ) : tailGap h (n+1) = tailGap h n - width h n := by
  unfold tailGap width inc
  ring

/-- Add the discounted remaining gap to the lower increment.
The result is nondecreasing with the same limit. -/
theorem corrected_increments (hh : 0 < h) :
    Monotone (fun n => inc (bits h) n + (1 - decay h) * tailGap h n) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [tail_step]
  have hg := (step_control hh n).2.1
  unfold width
  linarith

theorem tail_limit (hh : 0 < h) : Tendsto (tailGap h) atTop (𝓝 0) := by
  have lim : Tendsto (fun n => recordedBits h n - bits h n) atTop (𝓝 (b h + c h)) :=
    (bits_sandwich hh).gap_limit
  have hp := lim.const_sub (b h + c h)
  rw [sub_self] at hp
  exact hp

/-- The finite deficit of the lower increment controls the combined error
of the two lines, even when the upper increment is a loose bound. -/
theorem lower_deficit (hh : 0 < h) (n : ℕ) :
    (1 - decay h) * tailGap h n ≤ r h - inc (bits h) n := by
  have hp := (rate_limits hh).1.add ((tail_limit hh).const_mul (1 - decay h))
  rw [mul_zero, add_zero] at hp
  rw [le_sub_iff_add_le, add_comm]
  apply ge_of_tendsto hp
  filter_upwards [eventually_ge_atTop n] with k hk
  exact corrected_increments hh hk

/-- An observable bound on the whole sum of future bracket widths.
Both inequalities are strict for every finite n, including n = 0. -/
theorem adaptive_tail (hh : 0 < h) (n : ℕ) :
    width h n < tailGap h n ∧ tailGap h n < width h n / (1 - decay h) := by
  have hpos := lower_deficit hh n
  have hst := (strict_bracket hh n).2
  have hs := strict_errors hh (n+1)
  have hp' : 0 < tailGap h (n+1) := by
    unfold tailGap
    unfold upperError at hs
    linarith [hs.1, hs.2]
  rw [tail_step, sub_pos] at hp'
  refine ⟨hp', ?_⟩
  rw [lt_div_iff₀ (sub_pos.mpr (decay_range hh).2)]
  unfold width
  linarith

theorem tail_contracts (hh : 0 < h) (n : ℕ) :
    0 < tailGap h (n+1) ∧ tailGap h (n+1) < decay h * tailGap h n := by
  obtain ⟨hlo,hhi⟩ := adaptive_tail hh n
  rw [lt_div_iff₀ (sub_pos.mpr (decay_range hh).2)] at hhi
  rw [tail_step]
  exact ⟨sub_pos.mpr hlo, by linarith⟩

/-- The supremum for the stationary chain is never attained by finite flanks. -/
theorem recordCMI_lt (hh : 0 < h) (m n k : ℕ) :
    recordCMI h m n k < upperError h n := by
  have hm := recorded_residual_decreases hh (show n+m ≤ n+m+k by omega)
  have hk := (strict_errors hh (n+k)).2
  simp only [recordCMI, upperError, Nat.cast_add] at hm hk ⊢
  linarith

/-- One extra site on the right gives positive conditional mutual information
as long as the left block is nonempty, however wide the middle block is. -/
theorem recordCMI_pos (hh : 0 < h) {m n k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    0 < recordCMI h m n k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hb := (recordCMI_bounds hh m n j).1
  have hcmp := (bits_sandwich hh).hi (show n+j+1 ≤ n+m+j by omega)
  have hs := (strict_increments hh (n+j)).2
  unfold inc at hs hcmp
  unfold recordCMI at hb ⊢
  rw [Nat.add_succ n j, Nat.add_succ (n+m) j]
  linarith

theorem recordCMI_zero_iff (hh : 0 < h) (m n k : ℕ) :
    recordCMI h m n k = 0 ↔ m = 0 ∨ k = 0 := by
  constructor
  · intro he
    by_contra! hne
    have hp : 0 < recordCMI h m n k :=
      recordCMI_pos hh (Nat.pos_of_ne_zero hne.1) (Nat.pos_of_ne_zero hne.2)
    exact hp.ne' he
  · rintro (rfl|rfl) <;> simp [recordCMI]

end Wave
