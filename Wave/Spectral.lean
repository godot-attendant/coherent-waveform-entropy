module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.NoncommRing

@[expose] public section

noncomputable section
open Matrix
open scoped Kronecker MatrixOrder

namespace Wave

/-! Spectral coordinates for real positive definite matrices.
All logarithms are natural. No choice of an eigenbasis affects the entropy. -/

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {A B : Matrix I I ℝ}


/-- An orthonormal eigenbasis with strictly positive eigenvalues. -/
structure Frame (A : Matrix I I ℝ) where
  U : Matrix I I ℝ
  d : I → ℝ
  pos : ∀ i, 0 < d i
  left : Uᵀ * U = 1
  right : U * Uᵀ = 1
  decomp : A = U * diagonal d * Uᵀ

def spectral (h : A.PosDef) : Frame A where
  U := h.isHermitian.eigenvectorUnitary
  d := h.isHermitian.eigenvalues
  pos := h.eigenvalues_pos
  left := by
    simpa only [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self h.isHermitian.eigenvectorUnitary
  right := by
    simpa only [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self h.isHermitian.eigenvectorUnitary
  decomp := by
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h.isHermitian.spectral_theorem

namespace Frame

variable (a : Frame A) (b : Frame B)

theorem act : A * a.U = a.U * diagonal a.d := by
  calc
    _ = (a.U * diagonal a.d * a.Uᵀ) * a.U := congrArg (· * a.U) a.decomp
    _ = _ := by rw [mul_assoc, a.left, mul_one]

theorem coact : a.Uᵀ * A = diagonal a.d * a.Uᵀ := by
  calc
    _ = a.Uᵀ * (a.U * diagonal a.d * a.Uᵀ) := congrArg (a.Uᵀ * ·) a.decomp
    _ = _ := by rw [← mul_assoc, ← mul_assoc, a.left, one_mul]

def applyFn (f : ℝ → ℝ) := a.U * diagonal (f ∘ a.d) * a.Uᵀ

/-- A rectangular intertwiner commutes with the functional calculus. -/
theorem naturality {D : Matrix J J ℝ} (c : Frame D) (f : ℝ → ℝ)
    (T : Matrix I J ℝ) (h : A * T = T * D) :
    a.applyFn f * T = T * c.applyFn f := by
  let M := a.Uᵀ * T * c.U
  have hM : diagonal a.d * M = M * diagonal c.d := by
    dsimp [M]
    calc
      _ = a.Uᵀ * (A * T) * c.U := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← a.coact, Matrix.mul_assoc a.Uᵀ A]
      _ = _ := by rw [h]; simp only [Matrix.mul_assoc, c.act]
  have hF : diagonal (f ∘ a.d) * M = M * diagonal (f ∘ c.d) := by
    ext i j
    have he := congrArg (fun Z => Z i j) hM
    simp only [diagonal_mul, mul_diagonal, Function.comp_apply] at he ⊢
    by_cases hz : M i j = 0
    · simp [hz]
    · have hdc := mul_right_cancel₀ hz (he.trans (mul_comm _ _))
      rw [hdc, mul_comm]
  calc
    _ = a.U * (diagonal (f ∘ a.d) * M) * c.Uᵀ := by
      simp only [applyFn, M, Matrix.mul_assoc, c.right, Matrix.mul_one]
    _ = _ := by rw [hF]; simp only [applyFn, M, ← Matrix.mul_assoc, a.right, Matrix.one_mul]

theorem tr_eq : A.trace = ∑ i, a.d i := by
  exact (congrArg Matrix.trace a.decomp).trans (by rw [trace_mul_cycle, a.left, one_mul, trace_diagonal])

theorem trace_change (X : Matrix I I ℝ) : (a.Uᵀ * X * a.U).trace = X.trace := by
  rw [trace_mul_cycle, a.right, one_mul]

end Frame

/-- The fallback is irrelevant, as the entropy arguments below are proved positive definite. -/
def mlog (A : Matrix I I ℝ) : Matrix I I ℝ := by
  classical
  exact if h : A.PosDef then (spectral h).applyFn Real.log else 0

def entropy (A : Matrix I I ℝ) : ℝ := -(A * mlog A).trace
def rel (A B : Matrix I I ℝ) : ℝ := (A * mlog A).trace - (A * mlog B).trace

theorem Frame.pd (a : Frame A) : A.PosDef := by
  have hD := (posDef_diagonal_iff.mpr a.pos)
  have hU : IsUnit a.U := ⟨⟨a.U, a.Uᵀ, a.right, a.left⟩, rfl⟩
  have h := hU.posDef_star_right_conjugate_iff.mpr hD
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ← a.decomp] using h

theorem Frame.log_eq (a : Frame A) : mlog A = a.applyFn Real.log := by
  have h := (spectral a.pd).naturality a Real.log 1 (by simp)
  simpa [mlog, a.pd] using h

theorem Frame.entropy_eq (a : Frame A) :
    entropy A = -(∑ i, a.d i * Real.log (a.d i)) := by
  unfold entropy
  rw [a.log_eq, Frame.applyFn, ← mul_assoc, ← mul_assoc, a.act, trace_mul_cycle,
      ← mul_assoc, a.left, one_mul, diagonal_mul_diagonal, trace_diagonal]
  rfl

end Wave
