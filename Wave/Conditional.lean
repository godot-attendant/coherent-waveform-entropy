module

public import Wave.Exponential
public import Wave.Stationary

@[expose] public section

noncomputable section
open Filter Topology

namespace Wave

/-! Conditional mutual information of three consecutive sign registers in
the stationary family of recorded word-space matrices. The outer lengths
are arbitrary. The envelope is attained in the limit of two long flanks. -/

/-- Entropic formula with left, middle and right lengths m, n and k. -/
def recordCMI (h : ℝ) (m n k : ℕ) : ℝ :=
  recordedBits h (n+m) + recordedBits h (n+k) -
    recordedBits h n - recordedBits h (n+m+k)

def upperError (h : ℝ) (n : ℕ) : ℝ := (n:ℝ)*r h + c h - recordedBits h n

variable {h : ℝ}

theorem recordCMI_bounds (hh : 0 < h) (m n k : ℕ) :
    0 ≤ recordCMI h m n k ∧ recordCMI h m n k ≤ upperError h n := by
  constructor
  · induction k with
    | zero => simp [recordCMI]
    | succ k ih =>
      have hcmp := (bits_sandwich hh).hi (show n+k ≤ n+m+k by omega)
      unfold recordCMI at ih ⊢
      rw [Nat.add_succ n k, Nat.add_succ (n+m) k]
      unfold inc at hcmp
      linarith
  · have hm := recorded_residual_decreases hh (show n+m ≤ n+m+k by omega)
    have hk := (finite_envelope hh (n+k)).2.2.2
    simp only [recordCMI, upperError, Nat.cast_add] at hm hk ⊢
    linarith

theorem recordCMI_exp (hh : 0 < h) (m n k : ℕ) :
    0 ≤ recordCMI h m (n+1) k ∧
      recordCMI h m (n+1) k ≤ remainderBound h * decay h ^ n := by
  obtain ⟨hl,hu⟩ := recordCMI_bounds hh m (n+1) k
  have g := exponential_affine hh n
  dsimp only [upperError] at hu
  dsimp only at g
  exact ⟨hl, by linarith [g.1, g.2.2]⟩

theorem recordCMI_limit (hh : 0 < h) (n : ℕ) :
    Tendsto (fun m => recordCMI h m n m) atTop (𝓝 (upperError h n)) := by
  have e : Tendsto (upperError h) atTop (𝓝 0) := (bits_sandwich hh).upper_affine
  have h₁ : Tendsto (fun m : ℕ => n+m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_add_left m n) tendsto_id
  have h₂ : Tendsto (fun m : ℕ => n+m+m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_add_right (n+m) m) h₁
  have ht := ((e.comp h₂).sub ((e.comp h₁).const_mul 2)).const_add (upperError h n)
  rw [mul_zero, sub_zero, add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun m => ?_)
  simp only [Function.comp_apply, recordCMI, upperError, Nat.cast_add]
  ring

/-- The upper residual is the exact least uniform CMI bound at fixed middle length.
The supremum ranges over all finite left and right lengths. -/
theorem recordCMI_lub (hh : 0 < h) (n : ℕ) :
    IsLUB (Set.range (fun p : ℕ × ℕ => recordCMI h p.1 n p.2)) (upperError h n) := by
  constructor
  · rintro _ ⟨⟨m,k⟩,rfl⟩
    exact (recordCMI_bounds hh m n k).2
  · intro b hb
    apply le_of_tendsto (recordCMI_limit hh n)
    exact Eventually.of_forall fun m => hb (show recordCMI h m n m ∈
      Set.range (fun p : ℕ × ℕ => recordCMI h p.1 n p.2) from ⟨(m,m),rfl⟩)

theorem upperError_zero (h : ℝ) : upperError h 0 = c h := by
  simp [upperError, recorded_eq]

end Wave
