module

public import Wave.Comparison
public import Wave.Products

@[expose] public section

noncomputable section
open Matrix
open scoped Kronecker MatrixOrder

namespace Wave

/-! Entropy under removal of off-block entries, also called pinching.
The block labels need not themselves form a finite type. -/

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {A B : Matrix I I ℝ}

variable {L : Type} [DecidableEq L]

def pinch (p : I → L) (A : Matrix I I ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => if p i = p j then A i j else 0

omit [Fintype I] [DecidableEq I] in
@[simp] theorem pinch_apply (p : I → L) (A : Matrix I I ℝ) (i j : I) :
    pinch p A i j = if p i = p j then A i j else 0 := rfl

omit [Fintype I] [DecidableEq I] in
theorem pinch_pd (p : I → L) (ha : A.PosDef) : (pinch p A).PosDef := by
  let e : I → I × L := fun i => (i, p i)
  have he : Function.Injective e := fun _ _ h => congrArg Prod.fst h
  have eq : pinch p A = (A ⊗ₖ (1 : Matrix L L ℝ)).submatrix e e := by
    ext i j
    simp [e, Matrix.one_apply, Matrix.kroneckerMap_apply]
  rw [eq]
  exact (ha.kronecker PosDef.one).submatrix he

omit [DecidableEq I] in
@[simp] theorem trace_pinch (p : I → L) (A : Matrix I I ℝ) :
    (pinch p A).trace = A.trace := by simp [trace, diag_apply]

theorem mlog_pinch_off (p : I → L) (ha : A.PosDef) (i j : I) (hij : p i ≠ p j) :
    mlog (pinch p A) i j = 0 := by
  let a := spectral (pinch_pd p ha)
  let d := fun k => if p k = p i then (1 : ℝ) else 0
  have h : pinch p A * diagonal d = diagonal d * pinch p A := by
    ext k l
    rw [mul_diagonal, diagonal_mul, pinch_apply]
    by_cases he : p k = p l
    · simp [d, he, mul_comm]
    · simp [he]
  have he := a.naturality a Real.log _ h
  rw [← a.log_eq] at he
  have he' := congrArg (fun X => X i j) he
  simpa [mul_diagonal, diagonal_mul, d, Ne.symm hij] using he'.symm

theorem rel_pinch (p : I → L) (ha : A.PosDef) :
    rel A (pinch p A) = entropy (pinch p A) - entropy A := by
  have h : (A * mlog (pinch p A)).trace =
      (pinch p A * mlog (pinch p A)).trace := by
    simp only [trace, diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : p i = p j
    · simp [hij]
    · rw [mlog_pinch_off p ha j i (Ne.symm hij), mul_zero, mul_zero]
  unfold rel entropy
  rw [h]
  ring

theorem entropy_pinch (p : I → L) (ha : A.PosDef) :
    entropy A ≤ entropy (pinch p A) := by
  rw [← sub_nonneg, ← rel_pinch p ha]
  exact rel_nonneg ha (pinch_pd p ha) (trace_pinch p A).symm

theorem entropy_pinch_bound (p : I → L) (ha : A.PosDef) (tr : A.trace = 1)
    {C : ℝ} (hc : 0 < C) (h : (C • pinch p A - A).PosSemidef) :
    entropy (pinch p A) ≤ entropy A + Real.log C := by
  have hi := h.smul (inv_nonneg.mpr hc.le)
  rw [smul_sub, inv_smul_smul₀ hc.ne'] at hi
  have hle := rel_mono_ref ha (pinch_pd p ha) (ha.smul (inv_pos.mpr hc)) hi
  rw [rel_pinch p ha, rel_scale ha (inv_pos.mpr hc), Real.log_inv, tr] at hle
  linarith

end Wave
