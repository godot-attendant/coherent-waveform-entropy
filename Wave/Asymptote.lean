module

public import Wave.Sharp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

noncomputable section
open Filter Topology

namespace Wave

/-! Identification of the affine coefficients, including the rate per unit time.
All limits are along natural word lengths at a fixed positive real step. -/

lemma mean_of_offset {f : ℕ → ℝ} {s d : ℝ}
    (hd : Tendsto (fun n : ℕ => f n - (n:ℝ)*s) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => f n / (n:ℝ)) atTop (𝓝 s) := by
  have ht := (hd.mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))).add_const s
  rw [mul_zero, zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hne : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

variable {h : ℝ}

theorem offset_limits (hh : 0 < h) :
    Tendsto (fun n : ℕ => bits h n - (n:ℝ)*r h) atTop (𝓝 (-b h)) ∧
    Tendsto (fun n : ℕ => recordedBits h n - (n:ℝ)*r h) atTop (𝓝 (c h)) := by
  have e := bits_sandwich hh
  refine ⟨?_, e.surplus_limit⟩
  exact e.loss_limit.neg.congr' (Eventually.of_forall fun n => neg_sub _ _)

theorem entropy_per_time (hh : 0 < h) :
    Tendsto (fun n : ℕ => bits h n / ((n:ℝ)*h)) atTop (𝓝 (r h / h)) := by
  have ht := (mean_of_offset (offset_limits hh).1).div_const h
  exact ht.congr' (Eventually.of_forall fun n => div_div _ _ _)

/-- The physical entropy alone identifies its slope and intercept. -/
theorem unique_asymptote (hh : 0 < h) {s t : ℝ}
    (ht : Tendsto (fun n : ℕ => bits h n - (n:ℝ)*s) atTop (𝓝 t)) :
    s = r h ∧ t = -b h := by
  have hu := (offset_limits hh).1
  have hs := tendsto_nhds_unique (mean_of_offset ht) (mean_of_offset hu)
  subst s
  exact ⟨rfl, tendsto_nhds_unique ht hu⟩

/-- The recorded entropy also identifies its two coefficients. -/
theorem unique_recorded (hh : 0 < h) {s t : ℝ}
    (ht : Tendsto (fun n : ℕ => recordedBits h n - (n:ℝ)*s) atTop (𝓝 t)) :
    s = r h ∧ t = c h := by
  have hu := (offset_limits hh).2
  have hs := tendsto_nhds_unique (mean_of_offset ht) (mean_of_offset hu)
  subst s
  exact ⟨rfl, tendsto_nhds_unique ht hu⟩

/-- Total width of the finite-block brackets, in bits. -/
theorem sum_width (hh : 0 < h) :
    HasSum (fun n => inc (recordedBits h) n - inc (bits h) n) (b h + c h) := by
  have e := bits_sandwich hh
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => sub_nonneg.mpr (e.order n)) _).mpr
  refine e.gap_limit.congr' (Eventually.of_forall fun n => ?_)
  simp only [Finset.sum_sub_distrib]
  simp only [inc, Finset.sum_range_sub, e.f0, e.g0, sub_zero]

/-- One entry point for the two bounds, their common rate and the
strictly negative intercept of the physical entropy. -/
theorem waveform_theorem (hh : 0 < h) :
    0 < r h ∧ r h < 1 ∧ 0 < b h ∧ 0 < c h ∧ b h + c h ≤ penalty h ∧
    0 < decay h ∧ decay h < 1 ∧
    StrictMono (inc (bits h)) ∧ StrictAnti (inc (recordedBits h)) ∧
    (∀ n, inc (bits h) n < r h ∧ r h < inc (recordedBits h) n) ∧
    Tendsto (fun n : ℕ => bits h n - (n:ℝ)*r h) atTop (𝓝 (-b h)) ∧
    Tendsto (fun n : ℕ => recordedBits h n - (n:ℝ)*r h) atTop (𝓝 (c h)) ∧
    StrictAnti (fun n : ℕ => bits h n - ((n:ℝ)*r h - b h)) ∧ StrictAnti (upperError h) ∧
    (∀ n : ℕ, 0 < bits h n - ((n:ℝ)*r h - b h) ∧ 0 < upperError h n) ∧
    (∀ n : ℕ, tailGap h (n+1) ≤ remainderBound h * decay h ^ n) ∧
    (∀ n : ℕ, 0 < width h n ∧ width h (n+1) < decay h * width h n) ∧
    (∀ n : ℕ, width h n < tailGap h n ∧ tailGap h n < width h n / (1 - decay h)) := by
  obtain ⟨hl,hu⟩ := strict_rate hh
  obtain ⟨hb,hc,hcst⟩ := strict_constants hh
  obtain ⟨h₁,h₂⟩ := decay_range hh
  exact ⟨hl,hu,hb,hc,hcst,h₁,h₂,
    strictMono_nat_of_lt_succ (fun n => (strict_increments hh n).1),
    strictAnti_nat_of_succ_lt (fun n => (strict_increments hh n).2),
    strict_bracket hh, (offset_limits hh).1, (offset_limits hh).2,
    (strict_error_steps hh).1, (strict_error_steps hh).2, strict_errors hh,
    fun n => (exponential_gap hh n).2, width_contracts hh, adaptive_tail hh⟩

end Wave
