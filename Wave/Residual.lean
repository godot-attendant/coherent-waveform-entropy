module

public import Wave.Spectral
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section

noncomputable section
open Matrix
open scoped Kronecker MatrixOrder

namespace Wave

/-! Entropy certificates for approximate eigensystems. All matrix norms in this
file are Frobenius norms. No lower bound on the true smallest eigenvalue is used. -/

open scoped Matrix.Norms.Frobenius

namespace Residual

def term (x : ℝ) : ℝ := -(x * Real.log x)

lemma term_nonneg {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) : 0 ≤ term x :=
  neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hx.le (Real.log_nonpos hx.le hx'))

private lemma ordered {x y L : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy' : y ≤ 1)
    (hl : 1 ≤ L) (hc : -Real.log y ≤ L) :
    |term x - term y| ≤ L * |x-y| := by
  have hy := hx.trans_le hxy
  have hp := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at hp
  have hp' := mul_le_mul_of_nonneg_right hp hx.le
  rw [sub_mul (y/x), div_mul_cancel₀ _ hx.ne'] at hp'
  have hm := mul_le_mul_of_nonneg_left (Real.log_le_log hx hxy) hx.le
  have hd := sub_nonneg.mpr hxy
  have h₁ := mul_le_mul_of_nonneg_right hc hd
  have h₂ := mul_le_mul_of_nonneg_right hl hd
  have h₃ := mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hy.le hy') hd
  rw [abs_sub_comm x y, abs_of_nonneg hd, abs_le]
  unfold term
  constructor <;> linarith

/-- One-sided spectral cutoff. Only the trial eigenvalue y needs a log bound. -/
theorem secant {x y L : ℝ} (hx : 0 < x) (hx' : x ≤ 1) (hy : 0 < y) (hy' : y ≤ 1)
    (hl : 1 ≤ L) (hc : -Real.log y ≤ L) : |term x - term y| ≤ L * |x-y| := by
  rcases le_total x y with h|h
  · exact ordered hx h hy' hl hc
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact ordered hy h hx' hl ((neg_le_neg (Real.log_le_log hy h)).trans hc)

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}

lemma frob (Q : Matrix I I ℝ) : ‖Q‖ = √(∑ i, ∑ j, (Q i j)^2) := by
  simp only [frobenius_norm_def, Real.sqrt_eq_rpow, Real.rpow_two, Real.norm_eq_abs, sq_abs]

lemma frob_tr (Q : Matrix I I ℝ) : ‖Q‖ = √((Qᵀ * Q).trace) := by
  simp only [frob, trace, diag_apply, Matrix.mul_apply, transpose_apply, sq]
  rw [Finset.sum_comm]

lemma rotate (a : Frame A) (Q : Matrix I I ℝ) : ‖a.Uᵀ * Q‖ = ‖Q‖ := by
  rw [frob_tr, frob_tr, Matrix.transpose_mul, transpose_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc a.U, a.right, Matrix.one_mul]

lemma swap (V : Matrix I I ℝ) : ‖V*Vᵀ-1‖ = ‖Vᵀ*V-1‖ := by
  have h : (V * Vᵀ * (V * Vᵀ)).trace = (Vᵀ * V * (Vᵀ * V)).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm _ Vᵀ]
    simp only [Matrix.mul_assoc]
  simp only [frob_tr, transpose_sub, transpose_one, Matrix.transpose_mul, transpose_transpose,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, trace_sub, h,
    trace_mul_comm V Vᵀ]

lemma error_bound (V : Matrix I I ℝ) (j : I) :
    1-‖Vᵀ*V-1‖ ≤ ∑ i, (V i j)^2 ∧ ∑ i, (V i j)^2 ≤ 1+‖Vᵀ*V-1‖ := by
  have h := norm_apply_le_frobenius_norm (Vᵀ*V-1) j j
  simp only [Real.norm_eq_abs, Matrix.sub_apply, Matrix.mul_apply, transpose_apply,
    Matrix.one_apply_eq, abs_le, sq] at h ⊢
  constructor <;> linarith

/-- Entrywise rounding error to Frobenius error. -/
theorem rounding {M : Matrix I I ℝ} {e : ℝ} (he : 0 ≤ e)
    (h : ∀ i j, |A i j - M i j| ≤ e) :
    ‖A-M‖ ≤ (Fintype.card I:ℝ) * e := by
  rw [frob, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _i : I, ∑ _j : I, e^2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      simpa only [Matrix.sub_apply, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem residual_bound (M Q : Matrix I I ℝ) (y : I → ℝ)
    {e : ℝ} (ha : ‖A-M‖ ≤ e) :
    ‖A * Q - Q * diagonal y‖ ≤ ‖M * Q - Q * diagonal y‖ + e * ‖Q‖ := by
  calc
    _ = ‖M * Q - Q * diagonal y + (A-M) * Q‖ := by
      rw [Matrix.sub_mul]
      congr 1
      abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right
      ((frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg Q))) _)

lemma weighted (V : Matrix I I ℝ) (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (1-‖Vᵀ*V-1‖) * (∑ j, f j) ≤ ∑ i, ∑ j, (V i j)^2 * f j ∧
    (∑ i, ∑ j, (V i j)^2 * f j) ≤ (1+‖Vᵀ*V-1‖) * (∑ j, f j) := by
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (error_bound V j).1 (hf j),
    Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (error_bound V j).2 (hf j)⟩

lemma weighted_row (V : Matrix I I ℝ) (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (1-‖Vᵀ*V-1‖) * (∑ i, f i) ≤ ∑ i, ∑ j, (V i j)^2 * f i ∧
    (∑ i, ∑ j, (V i j)^2 * f i) ≤ (1+‖Vᵀ*V-1‖) * (∑ i, f i) := by
  have h := weighted Vᵀ f hf
  rw [transpose_transpose, swap, Finset.sum_comm] at h
  exact h

lemma cauchy (V W : Matrix I I ℝ) :
    (∑ i, ∑ j, |V i j| * |W i j|) ≤ ‖V‖ * ‖W‖ := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (I × I))
    (fun z => |V z.1 z.2|) (fun z => |W z.1 z.2|)
  simpa only [frob, Fintype.sum_prod_type, sq_abs] using h

lemma energy (a : Frame A) (Q : Matrix I I ℝ) (y : I → ℝ) (L : ℝ)
    (ha : A.trace ≤ 1) (hl : 1 ≤ L)
    (hy : ∀ j, 0 < y j ∧ y j ≤ 1 ∧ -Real.log (y j) ≤ L) :
    let V := a.Uᵀ * Q
    |(∑ i, ∑ j, (V i j)^2 * term (a.d i)) - (∑ i, ∑ j, (V i j)^2 * term (y j))| ≤
      L * ‖Q‖ * ‖A * Q - Q * diagonal y‖ := by
  let V := a.Uᵀ * Q
  let W := a.Uᵀ * (A * Q - Q * diagonal y)
  have hw (i j : I) : W i j = V i j * (a.d i - y j) := by
    dsimp [W, V]
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, a.coact, Matrix.mul_assoc,
        ← Matrix.mul_assoc a.Uᵀ Q, Matrix.sub_apply, diagonal_mul, mul_diagonal]
    ring
  have hd (i : I) : a.d i ≤ 1 := by
    rw [a.tr_eq] at ha
    exact (Finset.single_le_sum (f := a.d) (fun j _ => (a.pos j).le)
      (Finset.mem_univ i)).trans ha
  have hpoint (i j : I) :
      |(V i j)^2 * term (a.d i) - (V i j)^2 * term (y j)| ≤
      L * (|V i j| * |W i j|) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _), hw, abs_mul]
    have h := secant (a.pos i) (hd i) (hy j).1 (hy j).2.1 hl (hy j).2.2
    apply (mul_le_mul_of_nonneg_left h (sq_nonneg (V i j))).trans
    rw [← sq_abs (V i j)]
    exact le_of_eq (by ring)
  change |(∑ i, ∑ j, (V i j)^2 * term (a.d i)) - _| ≤ _
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, ∑ j, L * (|V i j| * |W i j|) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hpoint i j)
    _ = L * (∑ i, ∑ j, |V i j| * |W i j|) := by simp only [Finset.mul_sum]
    _ ≤ L * (‖V‖ * ‖W‖) :=
      mul_le_mul_of_nonneg_left (cauchy V W) (by linarith)
    _ = _ := by dsimp only [V, W]; rw [rotate a, rotate a, mul_assoc]

def trialEntropy (y : I → ℝ) : ℝ := ∑ j, term (y j)

/-- A posteriori entropy enclosure in nats, including the error of rounding A to M.
The proof works on subnormalized blocks without any trace normalization of y. -/
theorem enclosure (ha : A.PosDef) (ht : A.trace ≤ 1) (M Q : Matrix I I ℝ)
    (y : I → ℝ) {L e : ℝ} (hl : 1 ≤ L) (hm : ‖A-M‖ ≤ e)
    (hy : ∀ j, 0 < y j ∧ y j ≤ 1 ∧ -Real.log (y j) ≤ L)
    (hq : ‖Qᵀ * Q - 1‖ < 1) :
    let ε := ‖Qᵀ * Q - 1‖
    let δ := L * ‖Q‖ * (‖M * Q - Q * diagonal y‖ + e * ‖Q‖)
    ((1-ε)*trialEntropy y - δ) / (1+ε) ≤ entropy A ∧
      entropy A ≤ ((1+ε)*trialEntropy y + δ) / (1-ε) := by
  let a := spectral ha
  let V := a.Uᵀ * Q
  have hV : Vᵀ * V = Qᵀ * Q := by
    dsimp only [V]
    rw [Matrix.transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc a.U,
      a.right, Matrix.one_mul]
  have hd (i : I) : a.d i ≤ 1 := by
    rw [a.tr_eq] at ht
    exact (Finset.single_le_sum (f := a.d) (fun j _ => (a.pos j).le)
      (Finset.mem_univ i)).trans ht
  have hh : (∑ i, term (a.d i)) = entropy A := by
    rw [a.entropy_eq]
    simp only [term, Finset.sum_neg_distrib]
  have hx := weighted_row V (fun i => term (a.d i))
    (fun i => term_nonneg (a.pos i) (hd i))
  have hz := weighted V (fun j => term (y j)) (fun j => term_nonneg (hy j).1 (hy j).2.1)
  rw [hV, hh] at hx
  rw [hV, ← trialEntropy] at hz
  have hen := (energy a Q y L ht hl hy).trans (mul_le_mul_of_nonneg_left
    (residual_bound M Q y hm) (mul_nonneg (by linarith) (norm_nonneg Q)))
  have hmain := abs_le.mp hen
  dsimp only
  constructor
  · rw [div_le_iff₀ (by positivity : 0 < 1+‖Qᵀ * Q - 1‖)]
    linarith only [hx.2, hz.1, hmain.1]
  · rw [le_div_iff₀ (sub_pos.mpr hq)]
    linarith only [hx.1, hz.2, hmain.2]

end Residual
end Wave
