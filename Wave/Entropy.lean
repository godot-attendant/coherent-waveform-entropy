module

public import Wave.Model
public import Wave.PinchDPI

@[expose] public section

noncomputable section
open Matrix
open scoped Kronecker MatrixOrder

namespace Wave

/-! The entropy of the physical word ensemble and the entropy with an
orthogonal endpoint record. They have opposite discrete curvatures. -/

def marked (a : ℝ) (n : ℕ) := pinch endpoint (gram a n)
def S (a : ℝ) (n : ℕ) := entropy (gram a n)
def T (a : ℝ) (n : ℕ) := entropy (marked a n)

variable {a : ℝ} {m n : ℕ}

theorem marked_pd (ha : 0 < a) (n : ℕ) : (marked a n).PosDef := pinch_pd _ (gram_pd ha n)

@[simp] theorem marked_trace (a : ℝ) (n : ℕ) : (marked a n).trace = 1 := by
  rw [marked, trace_pinch, gram_trace]

@[simp] theorem S_zero (a : ℝ) : S a 0 = 0 := by
  have h0 : mlog (1 : Matrix (Word 0) (Word 0) ℝ) = 0 := by
    let e : Frame (1 : Matrix (Word 0) (Word 0) ℝ) :=
      { U := 1, d := fun _ => 1, pos := fun _ => zero_lt_one
        left := by simp
        right := by simp
        decomp := by simp }
    rw [e.log_eq]
    simp [Frame.applyFn, e, Function.comp_def]
  simp [S, entropy, gram_zero, h0]

@[simp] theorem T_zero (a : ℝ) : T a 0 = 0 := by
  have he : marked a 0 = gram a 0 := by
    rw [marked, gram_zero]
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.one_apply]
  rw [T, he, ← S, S_zero]

lemma marked_one (a : ℝ) : marked a 1 = diagonal (fun _ => (1/2 : ℝ)) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [marked, jump]
  · simp [marked, endpoint_inj.ne h, h]

@[simp] theorem T_one (a : ℝ) : T a 1 = Real.log 2 := by
  let e : Frame (marked a 1) :=
    { U := 1, d := fun _ => 1/2, pos := fun _ => by norm_num
      left := by simp
      right := by simp
      decomp := by simpa using marked_one a }
  rw [T, e.entropy_eq]
  simp [e]

theorem gap_nonneg (ha : 0 < a) (n : ℕ) : S a n ≤ T a n :=
  entropy_pinch _ (gram_pd ha n)

theorem gap_bound (ha : 0 < a) (n : ℕ) :
    T a n ≤ S a n + Real.log (theta (3*a/4)) := by
  cases n with
  | zero => simp [Real.log_nonneg (theta_ge_one (show 0 < 3*a/4 by positivity))]
  | succ n =>
    let e := join n 1
    rw [T, S, ← entropy_equiv (marked_pd ha _) e, ← entropy_equiv (gram_pd ha _) e,
        marked, pinch_pullback]
    apply boundary_entropy (show 0 < 3*a/4 by positivity) _ ((gram_pd ha _).submatrix e.injective)
      _ _ (endpoint_factor a n)
    · exact (e.sum_comp (fun x => gram a (n+1) x x)).trans (gram_trace a _)
    · exact ((gram_pd ha _).posSemidef.submatrix _).hadamard
        ((gauss_psd (by positivity) _).smul (by norm_num))


def cut (m n : ℕ) (x : Word (m+n)) := endpoint ((join m n).symm x).1

@[simp] theorem cut_join (x : Word m × Word n) : cut m n (join m n x) = endpoint x.1 := by
  simp [cut]

theorem cut_first (n : ℕ) : cut 1 n = @first (1+n) := by
  funext x
  obtain ⟨y, rfl⟩ := (join 1 n).surjective x
  rw [cut_join, first_one]

theorem gram_split (a : ℝ) (m n : ℕ) :
    (pinch (cut m n) (gram a (m+n))).submatrix (join m n) (join m n) =
      marked a m ⊗ₖ gram a n := by
  ext x y
  rw [submatrix_apply, pinch_apply, cut_join, cut_join, kroneckerMap_apply, marked,
    pinch_apply, gram_join]
  by_cases h : endpoint x.1 = endpoint y.1
  · rw [h, sub_self]
    simp only [ite_true, gram_apply]
  · simp [h]

theorem marked_split (a : ℝ) (m n : ℕ) :
    (pinch (cut m n) (marked a (m+n))).submatrix (join m n) (join m n) =
      marked a m ⊗ₖ marked a n := by
  ext x y
  rw [submatrix_apply, pinch_apply, cut_join, cut_join, kroneckerMap_apply, marked,
    marked, marked, pinch_apply, pinch_apply, pinch_apply, endpoint_join,
    endpoint_join, gram_join]
  by_cases h : endpoint x.1 = endpoint y.1
  · simp only [h, sub_self, add_right_inj, ite_true, gram_apply, mul_ite, mul_zero]
  · simp [h]

theorem gram_cut_entropy (ha : 0 < a) (m n : ℕ) :
    entropy (pinch (cut m n) (gram a (m+n))) = T a m + S a n := by
  rw [← entropy_equiv (pinch_pd _ (gram_pd ha _)) (join m n), gram_split,
    entropy_tensor (marked_pd ha _) (gram_pd ha _) (marked_trace _ _) (gram_trace _ _)]
  rfl

theorem marked_cut_entropy (ha : 0 < a) (m n : ℕ) :
    entropy (pinch (cut m n) (marked a (m+n))) = T a m + T a n := by
  rw [← entropy_equiv (pinch_pd _ (marked_pd ha _)) (join m n), marked_split,
    entropy_tensor (marked_pd ha _) (marked_pd ha _) (marked_trace _ _) (marked_trace _ _)]
  rfl

theorem first_gram_entropy (ha : 0 < a) (n : ℕ) :
    entropy (pinch first (gram a (n+1))) = Real.log 2 + S a n := by
  rw [Nat.add_comm n 1, ← cut_first, gram_cut_entropy ha, T_one]

theorem first_marked_entropy (ha : 0 < a) (n : ℕ) :
    entropy (pinch first (marked a (n+1))) = Real.log 2 + T a n := by
  rw [Nat.add_comm n 1, ← cut_first, marked_cut_entropy ha, T_one]

end Wave
