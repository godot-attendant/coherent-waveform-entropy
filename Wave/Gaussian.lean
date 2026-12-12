module

public import Wave.Spectral
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

noncomputable section
open Matrix
open scoped Kronecker MatrixOrder

namespace Wave

/-! A Gaussian kernel on any finite family is positive semidefinite. Keeping
the constant feature explicit proves strict positivity of its Schur multiplier. -/

variable {I : Type}

def gauss (a : ℝ) (x : I → ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => Real.exp (-a * (x i - x j)^2)

@[simp] lemma gauss_apply (a : ℝ) (x : I → ℝ) (i j : I) :
    gauss a x i j = Real.exp (-a * (x i - x j)^2) := rfl

def feature (a : ℝ) (x : I → ℝ) (i : I) : ℝ := Real.exp (-a * (x i)^2)

lemma rank_one_psd (u : I → ℝ) : (Matrix.of fun i j => u i * u j).PosSemidef := by
  simpa only [star_trivial, vecMulVec] using posSemidef_vecMulVec_self_star u

theorem exp_kernel_tail {a : ℝ} (ha : 0 ≤ a) (x : I → ℝ) :
    (gauss a x - Matrix.of fun i j => feature a x i * feature a x j).PosSemidef := by
  let u := feature a x
  let F : ℕ → Matrix I I ℝ := fun n => Matrix.of fun i j =>
    u i * u j * ((2*a*x i*x j) ^ n / (n.factorial : ℝ))
  have hf (n : ℕ) : (F n).PosSemidef := by
    let v := fun i => u i * (x i ^ n)
    have he : F n = ((2*a)^n / (n.factorial : ℝ)) • (Matrix.of fun i j => v i * v j) := by
      ext i j
      simp only [F, v, of_apply, Matrix.smul_apply, smul_eq_mul, mul_pow]
      ring
    rw [he]
    exact (rank_one_psd v).smul (by positivity)
  have hsum : HasSum F (gauss a x) := by
    change HasSum (fun n i j => F n i j) (fun i j => gauss a x i j)
    apply Pi.hasSum.mpr
    intro i
    apply Pi.hasSum.mpr
    intro j
    have h := (NormedSpace.expSeries_div_hasSum_exp (2*a*x i*x j)).mul_left (u i * u j)
    rw [← Real.exp_eq_exp_ℝ] at h
    have he : u i * u j * Real.exp (2 * a * x i * x j) = gauss a x i j := by
      rw [gauss_apply]
      unfold u feature
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [he] at h
    exact h
  have htail := hsum.sub (hasSum_ite_eq (0 : ℕ) (F 0))
  have hpos := _root_.PosSemidef.of_hasSum htail (by
    intro n
    by_cases hn : n = 0
    · simpa [hn] using (Matrix.PosSemidef.zero : (0 : Matrix I I ℝ).PosSemidef)
    · simpa [hn] using hf n)
  have h0 : F 0 = Matrix.of fun i j => feature a x i * feature a x j := by
    ext i j
    simp [F, u]
  rwa [h0] at hpos

theorem gauss_psd {a : ℝ} (ha : 0 ≤ a) (x : I → ℝ) : (gauss a x).PosSemidef := by
  have h := (exp_kernel_tail ha x).add (rank_one_psd (feature a x))
  rwa [sub_add_cancel] at h

theorem hadamard_gauss_pd [Fintype I] [DecidableEq I] {A : Matrix I I ℝ} (hA : A.PosDef)
    {a : ℝ} (ha : 0 ≤ a) (x : I → ℝ) : (A ⊙ gauss a x).PosDef := by
  let u := feature a x
  let D := diagonal u
  have hd : D.PosDef := posDef_diagonal_iff.mpr fun _ => Real.exp_pos _
  have hD := hd.isUnit.posDef_star_right_conjugate_iff.mpr hA
  let K : Matrix I I ℝ := Matrix.of fun i j => u i * u j
  have he : D * A * star D = A ⊙ K := by
    ext i j
    simp only [D, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      diagonal_transpose, mul_diagonal, diagonal_mul, hadamard_apply, K, of_apply]
    ring
  rw [he] at hD
  have hm : (A ⊙ K + A ⊙ (gauss a x - K)) = A ⊙ gauss a x := by
    ext i j
    simp only [Matrix.add_apply, hadamard_apply, Matrix.sub_apply]
    ring
  rw [← hm]
  exact hD.add_posSemidef (hA.posSemidef.hadamard (exp_kernel_tail ha x))

end Wave
