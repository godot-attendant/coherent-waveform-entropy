module

public import Wave.Spectral

@[expose] public section

noncomputable section
open Matrix
open scoped Kronecker MatrixOrder

namespace Wave

/-! Two elementary entropy identities and the reference point for comparison. -/

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {A B : Matrix I I ℝ}

variable {D : Matrix J J ℝ}

def Frame.toEquiv (a : Frame A) (e : J ≃ I) : Frame (A.submatrix e e) where
  U := a.U.submatrix e e
  d := a.d ∘ e
  pos j := a.pos (e j)
  left := by
    change (a.Uᵀ.submatrix e e) * a.U.submatrix e e = 1
    rw [submatrix_mul_equiv, a.left, submatrix_one_equiv]
  right := by
    change (a.U.submatrix e e) * a.Uᵀ.submatrix e e = 1
    rw [submatrix_mul_equiv, a.right, submatrix_one_equiv]
  decomp := by
    change _ = a.U.submatrix e e * diagonal (a.d ∘ e) * a.Uᵀ.submatrix e e
    rw [← submatrix_diagonal_equiv, submatrix_mul_equiv, submatrix_mul_equiv]
    exact congrArg (fun M : Matrix I I ℝ => M.submatrix e e) a.decomp

theorem entropy_equiv (h : A.PosDef) (e : J ≃ I) :
    entropy (A.submatrix e e) = entropy A := by
  rw [((spectral h).toEquiv e).entropy_eq, (spectral h).entropy_eq]
  exact congrArg Neg.neg (e.sum_comp (fun i => (spectral h).d i * Real.log ((spectral h).d i)))

def Frame.tensor (a : Frame A) (d : Frame D) : Frame (A ⊗ₖ D) where
  U := a.U ⊗ₖ d.U
  d := fun p => a.d p.1 * d.d p.2
  pos p := mul_pos (a.pos _) (d.pos _)
  left := by
    change (a.Uᵀ ⊗ₖ d.Uᵀ) * (a.U ⊗ₖ d.U) = 1
    rw [← mul_kronecker_mul, a.left, d.left, one_kronecker_one]
  right := by
    change (a.U ⊗ₖ d.U) * (a.Uᵀ ⊗ₖ d.Uᵀ) = 1
    rw [← mul_kronecker_mul, a.right, d.right, one_kronecker_one]
  decomp := by
    change _ = (a.U ⊗ₖ d.U) * diagonal (fun p => a.d p.1 * d.d p.2) * (a.Uᵀ ⊗ₖ d.Uᵀ)
    rw [← diagonal_kronecker_diagonal, ← mul_kronecker_mul, ← mul_kronecker_mul]
    exact congrArg₂ (fun X Y => X ⊗ₖ Y) a.decomp d.decomp

theorem entropy_tensor (ha : A.PosDef) (hd : D.PosDef) (ta : A.trace = 1) (td : D.trace = 1) :
    entropy (A ⊗ₖ D) = entropy A + entropy D := by
  let a := spectral ha
  let d := spectral hd
  have sa := a.tr_eq.symm.trans ta
  have sd := d.tr_eq.symm.trans td
  rw [(a.tensor d).entropy_eq, a.entropy_eq, d.entropy_eq, Fintype.sum_prod_type]
  dsimp only [Frame.tensor]
  simp_rw [Real.log_mul (a.pos _).ne' (d.pos _).ne']
  have hterm (i : I) (j : J) :
      a.d i * d.d j * (Real.log (a.d i) + Real.log (d.d j)) =
      a.d i * Real.log (a.d i) * d.d j + a.d i * (d.d j * Real.log (d.d j)) := by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, sd, mul_one]
  rw [← Finset.sum_mul, sa, one_mul, neg_add]

def Frame.scale (a : Frame A) {c : ℝ} (hc : 0 < c) : Frame (c • A) where
  U := a.U
  d i := c * a.d i
  pos i := mul_pos hc (a.pos i)
  left := a.left
  right := a.right
  decomp := by
    have hD : diagonal (fun i => c * a.d i) = c • diagonal a.d := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hD, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg (c • ·) a.decomp

theorem rel_scale (ha : A.PosDef) {c : ℝ} (hc : 0 < c) :
    rel A (c • A) = -A.trace * Real.log c := by
  let a := spectral ha
  unfold rel
  rw [a.log_eq, (a.scale hc).log_eq]
  have eval (f : I → ℝ) : (A * (a.U * diagonal f * a.Uᵀ)).trace = ∑ i, a.d i * f i := by
    rw [← mul_assoc, ← mul_assoc, a.act, trace_mul_cycle, ← mul_assoc, a.left, one_mul,
      diagonal_mul_diagonal, trace_diagonal]
  dsimp only [Frame.applyFn, Frame.scale]
  rw [eval, eval, a.tr_eq, ← Finset.sum_sub_distrib, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply, Real.log_mul hc.ne' (a.pos _).ne']
  ring

end Wave
