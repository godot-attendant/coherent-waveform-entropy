module

public import Wave.StrictBounds

@[expose] public section

noncomputable section
open Matrix
open scoped Kronecker MatrixOrder

namespace Wave

/-! Public results, with step size h and entropy in bits. -/

open Filter Topology

variable {h : ℝ}

/-- Entropy rate per sign (in bits, not per unit time). -/
def r (h : ℝ) := rate (bits h)
/-- Magnitude of the negative affine intercept. -/
def b (h : ℝ) := loss (bits h)
/-- Corresponding positive intercept for the endpoint-recorded process. -/
def c (h : ℝ) := surplus (bits h) (recordedBits h)
/-- Length-independent entropy penalty for an orthogonal endpoint record. -/
def penalty (h : ℝ) := Real.log (theta (h^3 / 2)) / Real.log 2

theorem strict_rate (hh : 0 < h) : 0 < r h ∧ r h < 1 := by
  have e := bits_sandwich hh
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo := (e.bracket 0).1
  have hup := (e.bracket 1).2
  have ht := T_two_lt (strength_pos hh)
  rw [T_one] at ht
  rw [inc, e.f0, sub_zero, bits_eq] at hlo
  rw [inc, recorded_eq, recorded_eq, T_one, div_self hl.ne'] at hup
  constructor
  · exact lt_of_lt_of_le (div_pos (S_one_pos (strength_pos hh)) hl) hlo
  · apply lt_of_le_of_lt hup
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hl]
    linarith

theorem strict_constants (hh : 0 < h) : 0 < b h ∧ 0 < c h ∧ b h + c h ≤ penalty h := by
  have e := bits_sandwich hh
  have hr := (e.bracket 1).1
  have ht := e.residual 1
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu : recordedBits h 1 = 1 := by rw [recorded_eq, T_one, div_self hl.ne']
  have hs : bits h 1 + bits h 1 < bits h 2 := by
    rw [bits_eq, bits_eq, ← add_div]
    exact div_lt_div_of_pos_right (S_two_gt (strength_pos hh)) hl
  simp only [hu, Nat.cast_one, one_mul, inc] at hr ht
  have he : rate (bits h) < 1 := (strict_rate hh).2
  exact ⟨by unfold b; linarith [ht.1], by unfold c; linarith [ht.2], e.constants.2.2⟩

/-- The two-sided affine limit. The underlying matrix is specified by integrals of
squared differences of continuous segments (see halfDistance and signalGram). -/
theorem affine_entropy (hh : 0 < h) :
    0 < r h ∧ r h < 1 ∧ 0 < b h ∧ 0 < c h ∧ b h + c h ≤ penalty h ∧
    Tendsto (fun n : ℕ => bits h n - ((n:ℝ) * r h - b h)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ((n:ℝ) * r h + c h) - recordedBits h n) atTop (𝓝 0) := by
  obtain ⟨hl,hu⟩ := strict_rate hh
  obtain ⟨hb,hc,hbnd⟩ := strict_constants hh
  exact ⟨hl,hu,hb,hc,hbnd,(bits_sandwich hh).affine,(bits_sandwich hh).upper_affine⟩

theorem finite_envelope (hh : 0 < h) (n : ℕ) :
    (n:ℝ) * r h - b h ≤ bits h n ∧ bits h n ≤ (n:ℝ) * r h ∧
    (n:ℝ) * r h ≤ recordedBits h n ∧ recordedBits h n ≤ (n:ℝ) * r h + c h := by
  have e := bits_sandwich hh
  have u := e.residual n
  have v := e.finite_errors n
  exact ⟨sub_nonneg.mp u.1, sub_nonneg.mp v.1, sub_nonneg.mp v.2.1, sub_nonneg.mp u.2⟩

theorem residual_decreases (hh : 0 < h) :
    Antitone (fun n : ℕ => bits h n - ((n:ℝ)*r h - b h)) := by
  intro i j hij
  have hm := (bits_sandwich hh).loss_mono hij
  unfold r
  linarith

theorem increment_bounds (hh : 0 < h) (n : ℕ) :
    bits h (n+1) - bits h n ≤ r h ∧ r h ≤ recordedBits h (n+1) - recordedBits h n :=
  (bits_sandwich hh).bracket n

theorem rate_limits (hh : 0 < h) :
    Tendsto (inc (bits h)) atTop (𝓝 (r h)) ∧
    Tendsto (inc (recordedBits h)) atTop (𝓝 (r h)) ∧
    Tendsto (fun n : ℕ => (n:ℝ) * (inc (recordedBits h) n - inc (bits h) n)) atTop (𝓝 0) :=
  ⟨(bits_sandwich hh).lower_rate, (bits_sandwich hh).upper_rate, (bits_sandwich hh).width_vanish⟩

theorem finite_width (hh : 0 < h) (n : ℕ) :
    0 ≤ inc (recordedBits h) n - inc (bits h) n ∧
    inc (recordedBits h) n - inc (bits h) n ≤ penalty h / ((n:ℝ)+1) :=
  ⟨sub_nonneg.mpr ((bits_sandwich hh).order n), (bits_sandwich hh).width_bound n⟩

theorem bounds_per_time (hh : 0 < h) (n : ℕ) :
    (bits h (n+1) - bits h n) / h ≤ r h / h ∧
    r h / h ≤ (recordedBits h (n+1) - recordedBits h n) / h :=
  ⟨div_le_div_of_nonneg_right (increment_bounds hh n).1 hh.le,
    div_le_div_of_nonneg_right (increment_bounds hh n).2 hh.le⟩

/-- The unrecorded and recorded intercepts also admit separate, observable block limits. -/
theorem intercept_limits (hh : 0 < h) :
    Tendsto (fun n => bits h (n+n) - 2*bits h n) atTop (𝓝 (b h)) ∧
    Tendsto (fun n => 2*recordedBits h n - recordedBits h (n+n)) atTop (𝓝 (c h)) := by
  have e := bits_sandwich hh
  have hd : Tendsto (fun n : ℕ => n+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
  constructor
  · have ht := (e.loss_limit.const_mul 2).sub (e.loss_limit.comp hd)
    rw [show 2 * loss (bits h) - loss (bits h) = b h by unfold b; ring] at ht
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, Nat.cast_add]
    ring
  · have ht := (e.surplus_limit.const_mul 2).sub (e.surplus_limit.comp hd)
    rw [show 2 * surplus (bits h) (recordedBits h) - surplus (bits h) (recordedBits h) =
      c h by unfold c; ring] at ht
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, Nat.cast_add]
    ring

end Wave
