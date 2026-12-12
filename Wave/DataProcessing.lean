module

public import Wave.Comparison

@[expose] public section

noncomputable section
open Matrix
open scoped Kronecker MatrixOrder

namespace Wave

/-! An elementary proof of data processing for finite real Kraus families.
The proof works on the strictly positive cone, which suffices for these words. -/

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {A B : Matrix I I ℝ}

variable {K : Type} [Fintype K]

theorem factor_psd (h : A.PosSemidef) : ∃ U : Matrix I I ℝ, A = Uᵀ * U := by
  obtain ⟨U, hu⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  exact ⟨U, by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hu⟩

theorem trace_product_nonneg (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  obtain ⟨U, rfl⟩ := factor_psd ha
  rw [Matrix.mul_assoc, trace_mul_comm]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (hb.mul_mul_conjTranspose_same U).trace_nonneg

def channel (V : K → Matrix J I ℝ) (A : Matrix I I ℝ) : Matrix J J ℝ :=
  ∑ k, V k * A * (V k)ᵀ

def pull (V : K → Matrix J I ℝ) (X : Matrix J J ℝ) : Matrix I I ℝ :=
  ∑ k, (V k)ᵀ * X * V k

variable (V : K → Matrix J I ℝ)

omit [DecidableEq I] [DecidableEq J] in
theorem trace_pull (X : Matrix J J ℝ) (A : Matrix I I ℝ) :
    (X * channel V A).trace = (pull V X * A).trace := by
  rw [channel, pull, Matrix.mul_sum, Matrix.sum_mul, trace_sum, trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Matrix.mul_assoc, trace_mul_cycle]
  simp only [Matrix.mul_assoc]

theorem pull_tp (hv : ∑ k, (V k)ᵀ * V k = 1) (A : Matrix I I ℝ) :
    (channel V A).trace = A.trace := by
  simpa only [pull, Matrix.mul_one, Matrix.one_mul, hv] using trace_pull V 1 A

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem pull_transpose (X : Matrix J J ℝ) : (pull V X)ᵀ = pull V Xᵀ := by
  simp only [pull, transpose_sum, Matrix.transpose_mul, transpose_transpose, Matrix.mul_assoc]

omit [DecidableEq J] in
theorem pull_square (hv : ∑ k, (V k)ᵀ * V k = 1) (X : Matrix J J ℝ) :
    (pull V (Xᵀ * X) - (pull V X)ᵀ * pull V X).PosSemidef := by
  let Y := pull V X
  have ident :
      (∑ k, (X * V k - V k * Y)ᵀ * (X * V k - V k * Y)) =
          pull V (Xᵀ * X) - Yᵀ * Y := by
    have term (k : K) :
        (X * V k - V k * Y)ᵀ * (X * V k - V k * Y) =
          (V k)ᵀ * (Xᵀ * X) * V k - (V k)ᵀ * Xᵀ * V k * Y -
          (Yᵀ * ((V k)ᵀ * X * V k) - Yᵀ * ((V k)ᵀ * V k) * Y) := by
      simp only [transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      rw [sub_sub_sub_comm]
    simp_rw [term, Finset.sum_sub_distrib]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hv, Matrix.mul_one]
    change pull V (Xᵀ * X) - pull V Xᵀ * Y - (Yᵀ * Y - Yᵀ * Y) = _
    rw [← pull_transpose, sub_self, sub_zero]
  change (pull V (Xᵀ * X) - Yᵀ * Y).PosSemidef
  rw [← ident]
  refine posSemidef_sum _ fun k _ => ?_
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_conjTranspose_mul_self (X * V k - V k * Y)

omit [DecidableEq J] in
theorem trace_square_le (hv : ∑ k, (V k)ᵀ * V k = 1) (ha : A.PosSemidef)
    (X : Matrix J J ℝ) :
    ((pull V X)ᵀ * pull V X * A).trace ≤ (Xᵀ * X * channel V A).trace := by
  have h := trace_product_nonneg (pull_square V hv X) ha
  rwa [Matrix.sub_mul, trace_sub, ← trace_pull, sub_nonneg] at h

/-- Relative entropy contracts for a trace-preserving Kraus map when both input and
output pairs are strictly positive. No invertibility of the Kraus operators is needed. -/
theorem data_processing (hv : ∑ k, (V k)ᵀ * V k = 1)
    (ha : A.PosDef) (hb : B.PosDef)
    (hc : (channel V A).PosDef) (hd : (channel V B).PosDef) :
    rel (channel V A) (channel V B) ≤ rel A B := by
  apply rel_compare hc hd ha hb (pull_tp V hv A)
  intro s hs X
  refine ⟨pull V X, ?_⟩
  have h₁ := trace_square_le V hv ha.posSemidef X
  have h₂ := trace_square_le V hv hb.posSemidef Xᵀ
  rw [← pull_transpose, transpose_transpose, transpose_transpose] at h₂
  rw [score, score, trace_pull, trace_mul_cycle Xᵀ, trace_mul_cycle (pull V X)ᵀ]
  linarith [mul_le_mul_of_nonneg_left h₁ hs.1, mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hs.2)]

end Wave
