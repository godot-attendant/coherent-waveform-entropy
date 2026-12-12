module

public import Wave.Curvature

@[expose] public section

noncomputable section
open Matrix

namespace Wave

/-! The recorded Gram matrices are consistent finite marginals in the
tensor product of sign spaces. The traces below are written entrywise in
the word basis under the concatenation equivalence. -/

/-- Tracing out a prefix of any length leaves the same recorded suffix state. -/
theorem marked_trace_prefix (a : ℝ) (m n : ℕ) (u v : Word n) :
    (∑ x : Word m, marked a (m+n) (join m n (x,u)) (join m n (x,v))) =
      marked a n u v := by
  have h (x : Word m) :
      marked a (m+n) (join m n (x,u)) (join m n (x,v)) =
        marked a m x x * marked a n u v := by
    simpa only [submatrix_apply, pinch_apply, cut_join, ite_true, kroneckerMap_apply] using
      congrArg (fun A => A (x,u) (x,v)) (marked_split a m n)
  simp_rw [h]
  rw [← Finset.sum_mul]
  change (marked a m).trace * marked a n u v = _
  rw [marked_trace, one_mul]

/-- Tracing out a suffix of any length leaves the same recorded prefix state. -/
theorem marked_trace_suffix (a : ℝ) (m n : ℕ) (x y : Word m) :
    (∑ u : Word n, marked a (m+n) (join m n (x,u)) (join m n (y,u))) =
      marked a m x y := by
  have h (u : Word n) :
      marked a (m+n) (join m n (x,u)) (join m n (y,u)) =
        marked a m x y * marked a n u u := by
    simp only [marked, pinch_apply, endpoint_join, add_left_inj, gram_join]
    by_cases he : endpoint x = endpoint y
    · simp [he, gram_apply]
    · simp [he]
  simp_rw [h]
  rw [← Finset.mul_sum]
  change marked a m x y * (marked a n).trace = _
  rw [marked_trace, mul_one]

end Wave
