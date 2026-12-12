module

public import Wave.Spectral

@[expose] public section

noncomputable section
open Matrix
open scoped Kronecker MatrixOrder

namespace Wave

/-! A variational form of a derivative of quantum relative entropy.
The proof only uses the spectral theorem, completing squares and scalar calculus. -/

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {A B : Matrix I I ℝ}


def score (A B : Matrix I I ℝ) (s : ℝ) (X : Matrix I I ℝ) : ℝ :=
  2 * (X * A).trace - (1 - s) * (Xᵀ * B * X).trace - s * (Xᵀ * X * A).trace

namespace Frame

variable (a : Frame A) (b : Frame B)

def coords (X : Matrix I I ℝ) := b.Uᵀ * X * a.U

theorem tr_coords (X Y : Matrix I I ℝ) (f g : I → ℝ) :
    (Xᵀ * (b.U * diagonal f * b.Uᵀ) * Y * (a.U * diagonal g * a.Uᵀ)).trace =
      ∑ i, ∑ j, (a.coords b X j i) * (f j * a.coords b Y j i) * g i := by
  have eq :
      a.Uᵀ * (Xᵀ * (b.U * diagonal f * b.Uᵀ) * Y * (a.U * diagonal g * a.Uᵀ)) * a.U =
      (a.coords b X)ᵀ * (diagonal f * a.coords b Y) * diagonal g := by
    simp only [coords, Matrix.transpose_mul, transpose_transpose, Matrix.mul_assoc, a.left,
      Matrix.mul_one]
  rw [← a.trace_change, eq]
  simp only [trace, diag_apply, mul_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_apply, Finset.sum_mul]
  simp only [transpose_apply, diagonal_mul]

theorem unit_diag : a.U * diagonal (fun _ : I => (1 : ℝ)) * a.Uᵀ = 1 := by
  rw [diagonal_one, mul_one, a.right]

theorem trace_pair : ∑ i, ∑ j, (a.coords b 1 j i) ^ 2 * a.d i = A.trace := by
  have h := a.tr_coords b 1 1 (fun _ => 1) a.d
  simp only [b.unit_diag, ← a.decomp, transpose_one, one_mul, sq] at h ⊢
  exact h.symm

theorem rel_pair : rel A B = ∑ i, ∑ j,
    (a.coords b 1 j i) ^ 2 * a.d i * (Real.log (a.d i) - Real.log (b.d j)) := by
  have ha := a.tr_coords b 1 1 (fun _ => 1) (fun i => Real.log (a.d i) * a.d i)
  have hb := a.tr_coords b 1 1 (Real.log ∘ b.d) a.d
  have hm : a.U * diagonal (fun i => Real.log (a.d i) * a.d i) * a.Uᵀ = mlog A * A := by
    rw [a.log_eq, applyFn]
    calc
      _ = (a.U * diagonal (Real.log ∘ a.d) * a.Uᵀ) * (a.U * diagonal a.d * a.Uᵀ) := by
        rw [Matrix.mul_assoc (a.U * diagonal _) a.Uᵀ, ← Matrix.mul_assoc a.Uᵀ,
          ← Matrix.mul_assoc a.Uᵀ, a.left, one_mul, ← mul_assoc, mul_assoc a.U (diagonal (Real.log ∘ a.d)),
          diagonal_mul_diagonal]
        rfl
      _ = _ := by rw [← a.decomp]
  simp only [b.unit_diag, hm, transpose_one, one_mul] at ha
  simp only [← a.decomp, transpose_one, one_mul, Matrix.mul_one] at hb
  change (b.applyFn Real.log * A).trace = _ at hb
  rw [← b.log_eq] at hb
  rw [rel, trace_mul_comm A, trace_mul_comm A, ha, hb, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Function.comp_apply]
  ring

def mix (s x y : ℝ) : ℝ := (1 - s) * y + s * x

lemma mix_pos {x y s : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 < mix s x y := by
  unfold mix
  rcases hs with ⟨h0, h1⟩
  rcases h0.eq_or_lt with rfl | hs'
  · simpa
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hy.le) (mul_pos hs' hx)

def optimum (s : ℝ) : ℝ :=
  ∑ i, ∑ j, (a.coords b 1 j i * a.d i) ^ 2 / mix s (a.d i) (b.d j)

theorem score_eq (s : ℝ) (X : Matrix I I ℝ) : score A B s X =
    ∑ i, ∑ j, (2 * (a.coords b 1 j i * a.d i) * a.coords b X j i -
      mix s (a.d i) (b.d j) * (a.coords b X j i) ^ 2) := by
  have h₁ := a.tr_coords b 1 X (fun _ => 1) a.d
  have h₂ := a.tr_coords b X X b.d (fun _ => 1)
  have h₃ := a.tr_coords b X X (fun _ => 1) a.d
  simp only [b.unit_diag, a.unit_diag, ← a.decomp, ← b.decomp,
    transpose_one, one_mul, mul_one] at h₁ h₂ h₃
  rw [score, h₁, h₂, h₃]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold mix
  ring

lemma scalar_le {t : ℝ} (ht : 0 < t) (u z : ℝ) :
    2 * u * z - t * z ^ 2 ≤ u ^ 2 / t := by
  rw [le_div_iff₀ ht]
  nlinarith [sq_nonneg (u - t * z)]

theorem le_optimum {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (X : Matrix I I ℝ) :
    score A B s X ≤ a.optimum b s := by
  rw [a.score_eq b, optimum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    scalar_le (mix_pos (a.pos i) (b.pos j) hs) _ _

theorem optimal {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ X, score A B s X = a.optimum b s := by
  let M : Matrix I I ℝ := Matrix.of fun j i =>
    a.coords b 1 j i * a.d i / mix s (a.d i) (b.d j)
  let X := b.U * M * a.Uᵀ
  have he : a.coords b X = M := by
    simp only [coords, X, Matrix.mul_assoc, a.left, mul_one]
    rw [← Matrix.mul_assoc, b.left, one_mul]
  refine ⟨X, ?_⟩
  rw [a.score_eq b, optimum, he]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hz := (mix_pos (a.pos i) (b.pos j) hs).ne'
  simp only [M, of_apply]
  field_simp
  ring

end Frame
end Wave
