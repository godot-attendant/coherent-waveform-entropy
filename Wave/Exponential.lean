module

public import Wave.Result
public import Wave.Forgetting

@[expose] public section

noncomputable section
open Matrix
open scoped Kronecker MatrixOrder

namespace Wave

/-! Exponential error control for the physical problem, uniformly in word length
at each fixed step size. The explicit factor can be extremely conservative. -/

open Filter Topology

def decay (h : ℝ) := 1 - Continuation.fullFraction (strength h)

theorem decay_range {h : ℝ} (hh : 0 < h) : 0 < decay h ∧ decay h < 1 := by
  unfold decay
  exact ⟨sub_pos.mpr (Continuation.fullFraction_lt (strength_pos hh)),
    sub_lt_self 1 (Continuation.fullFraction_pos (strength_pos hh))⟩

variable {h : ℝ}

/-- Initial gap budget in bits, after subtracting the first record cost. -/
def remainderBound (h : ℝ) := penalty h - (recordedBits h 1 - bits h 1)

theorem remainder_range (hh : 0 < h) :
    0 ≤ remainderBound h ∧ remainderBound h ≤ penalty h := by
  have he := bits_sandwich hh
  have hv := he.bound 1
  have hn := he.finite_errors 1
  unfold remainderBound penalty
  constructor <;> linarith [hn.1,hn.2.1]

theorem gap_increment_bound (hh : 0 < h) (m n : ℕ) :
    recordedBits h (m+(n+1)) - bits h (m+(n+1)) ≤
    recordedBits h (n+1) - bits h (n+1) + remainderBound h * decay h ^ n := by
  have he : h^3/2 = 3*strength h/4 := by unfold strength; ring
  rw [remainderBound, recorded_eq, bits_eq, recorded_eq, bits_eq, recorded_eq, bits_eq,
      penalty, he, decay, ← sub_div, ← sub_div, ← sub_div, ← sub_div,
      div_mul_eq_mul_div, ← add_div]
  exact div_le_div_of_nonneg_right (Continuation.tail_estimate (strength_pos hh) m n)
    (Real.log_nonneg (by norm_num))

/-- The entire remaining sum of increment widths, in bits. -/
theorem exponential_gap (hh : 0 < h) (n : ℕ) :
    0 ≤ b h + c h - (recordedBits h (n+1) - bits h (n+1)) ∧
      b h + c h - (recordedBits h (n+1) - bits h (n+1)) ≤ remainderBound h * decay h ^ n := by
  have hr := (bits_sandwich hh).residual (n+1)
  have hl : Tendsto (fun m : ℕ => recordedBits h (m+(n+1)) - bits h (m+(n+1)))
      atTop (𝓝 (b h + c h)) :=
    (bits_sandwich hh).gap_limit.comp (tendsto_add_atTop_nat (n+1))
  constructor
  · unfold b c
    linarith [hr.1,hr.2]
  · rw [sub_le_iff_le_add']
    exact le_of_tendsto hl (Eventually.of_forall fun m => gap_increment_bound hh m n)

/-- The individual errors are nonnegative and even their sum has a geometric upper bound. -/
theorem exponential_affine (hh : 0 < h) (n : ℕ) :
    let k := n+1
    let low := bits h k - ((k:ℝ) * r h - b h)
    let high := ((k:ℝ) * r h + c h) - recordedBits h k
    0 ≤ low ∧ 0 ≤ high ∧ low + high ≤ remainderBound h * decay h ^ n := by
  have hr := (bits_sandwich hh).residual (n+1)
  exact ⟨hr.1, hr.2, by linarith [(exponential_gap hh n).2]⟩

theorem exponential_width (hh : 0 < h) (n : ℕ) :
    0 ≤ inc (recordedBits h) (n+1) - inc (bits h) (n+1) ∧
      inc (recordedBits h) (n+1) - inc (bits h) (n+1) ≤ remainderBound h * decay h ^ n := by
  refine ⟨(finite_width hh _).1, ?_⟩
  unfold inc
  have h₁ := (exponential_gap hh n).2
  have h₂ := (exponential_gap hh (n+1)).1
  linarith

theorem recorded_residual_decreases (hh : 0 < h) :
    Antitone (fun n : ℕ => ((n:ℝ)*r h + c h) - recordedBits h n) := by
  intro i j hij
  have hm := (bits_sandwich hh).surplus_mono hij
  unfold r
  linarith

/-- In particular the finite-size approximation provides a rigorous interval
for the intercept as well as for the rate. -/
theorem finite_intercept (hh : 0 < h) (n : ℕ) :
    let k := n+1
    (k:ℝ) * inc (bits h) k - bits h k ≤ b h ∧
    b h ≤ (k:ℝ) * inc (recordedBits h) k - bits h k + remainderBound h * decay h ^ n := by
  have hr := increment_bounds hh (n+1)
  have hu := mul_le_mul_of_nonneg_left hr.1 (Nat.cast_nonneg (α := ℝ) (n+1))
  have hv := mul_le_mul_of_nonneg_left hr.2 (Nat.cast_nonneg (α := ℝ) (n+1))
  have hg := exponential_affine hh n
  dsimp only [inc] at hg ⊢
  constructor <;> linarith [hg.1,hg.2.1,hg.2.2]

end Wave
