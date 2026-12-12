module

public import Wave.DataProcessing
public import Wave.Pinching

@[expose] public section

noncomputable section
open Matrix
open scoped Kronecker MatrixOrder

namespace Wave

/-! Adjoining a letter via a positive semidefinite kernel with normalized
diagonal sums defines a channel. -/

variable {I J : Type}

/-- The first coordinate indexes the old word, the second the new letter. -/
def extend (A : Matrix I I ℝ) (R : Matrix (I × J) (I × J) ℝ) : Matrix (I × J) (I × J) ℝ :=
  Matrix.of fun p q => A p.1 q.1 * R p q

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def lifts (Z : Matrix (I × J) (I × J) ℝ) (k : I × J) : Matrix (I × J) I ℝ :=
  Matrix.of fun p i => if p.1 = i then Z k p else 0

omit [DecidableEq J] in
lemma lifts_eq (Z : Matrix (I × J) (I × J) ℝ) (A : Matrix I I ℝ) :
    channel (lifts Z) A = extend A (Zᵀ * Z) := by
  ext p q
  simp only [channel, Matrix.sum_apply, extend, of_apply, Matrix.mul_apply, transpose_apply,
    lifts, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

omit [DecidableEq J] in
lemma lifts_complete (Z : Matrix (I × J) (I × J) ℝ)
    (h : ∀ i, ∑ j : J, (Zᵀ * Z) (i,j) (i,j) = 1) :
    ∑ k, (lifts Z k)ᵀ * lifts Z k = 1 := by
  ext i l
  simp only [Matrix.sum_apply, Matrix.mul_apply, transpose_apply, lifts, of_apply, Matrix.one_apply]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  by_cases hil : i = l
  · subst l
    simpa [Matrix.mul_apply, transpose_apply, ite_mul, Finset.sum_ite_irrel] using h i
  · simp [hil, Ne.symm hil, ite_mul, mul_ite, Finset.sum_ite_irrel]

theorem extension_pinch {L : Type} [DecidableEq L] (p : I → L)
    {A : Matrix I I ℝ} {R : Matrix (I × J) (I × J) ℝ} (ha : A.PosDef)
    (hr : R.PosSemidef) (hd : ∀ i, ∑ j : J, R (i,j) (i,j) = 1)
    (he : (extend A R).PosDef) :
    entropy (pinch (fun q => p q.1) (extend A R)) - entropy (extend A R) ≤
      entropy (pinch p A) - entropy A := by
  have hid : extend (pinch p A) R = pinch (fun q => p q.1) (extend A R) := by
    ext i j
    simp only [extend, of_apply, pinch_apply, ite_mul, zero_mul]
  rw [← rel_pinch _ he, ← rel_pinch p ha, ← hid]
  obtain ⟨Z, rfl⟩ := factor_psd hr
  rw [← lifts_eq, ← lifts_eq]
  refine data_processing _ (lifts_complete Z hd) ha (pinch_pd p ha) ?_ ?_
  · rwa [lifts_eq]
  · rw [lifts_eq, hid]
    exact pinch_pd _ he

end Wave
