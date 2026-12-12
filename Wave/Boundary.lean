module

public import Wave.Pinching
public import Wave.Gaussian
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

noncomputable section
open Matrix
open scoped Kronecker MatrixOrder

namespace Wave

/-! A length-independent pinching bound. The row estimate is on the
integer endpoints BEFORE pulling the Gaussian matrix back to the set of words. -/

def theta (a : ℝ) : ℝ := ∑' k : ℤ, Real.exp (-a * (k : ℝ)^2)

lemma lattice_summable {a : ℝ} (ha : 0 < a) :
    Summable fun k : ℤ => Real.exp (-a * (k : ℝ)^2) := by
  have h : Summable (fun n : ℕ => Real.exp (-a * (n : ℝ)^2)) := by
    apply Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr ha)
    intro n
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  rw [summable_int_iff_summable_nat_and_neg]
  simp only [Int.cast_neg, Int.cast_natCast, neg_sq]
  exact ⟨h,h⟩

lemma theta_ge_one {a : ℝ} (ha : 0 < a) : 1 ≤ theta a := by
  simpa [theta] using (lattice_summable ha).sum_le_tsum {0}
    (fun k _ => (Real.exp_pos _).le)

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The row-sum bound on a symmetric nonnegative kernel is a quadratic-form bound. -/
lemma row_bound {K : Matrix I I ℝ} (hk : K.IsHermitian) (hp : ∀ i j, 0 ≤ K i j)
    {c : ℝ} (hr : ∀ i, ∑ j, K i j ≤ c) :
    (c • (1 : Matrix I I ℝ) - K).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact (isHermitian_one.smul (show IsSelfAdjoint c by exact IsSelfAdjoint.all _)).sub hk
  intro x
  have hq : ∑ i, ∑ j, x i * (K i j * x j) ≤ ∑ i, c * (x i)^2 := by
    have hm : ∑ i, ∑ j, K i j * (x i)^2 ≤ ∑ i, c * (x i)^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hr _) (sq_nonneg _)
    have sym : ∑ i, ∑ j, K i j * (x j)^2 = ∑ i, ∑ j, K i j * (x i)^2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [show K i j = K j i by simpa using hk.apply j i]
    have hv : ∑ i, ∑ j, (x i * (K i j * x j) + x i * (K i j * x j)) ≤
        ∑ i, ∑ j, (K i j * (x i)^2 + K i j * (x j)^2) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      nlinarith [mul_nonneg (hp i j) (sq_nonneg (x i - x j))]
    simp only [Finset.sum_add_distrib, sym] at hv
    linarith
  rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  refine hq.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  ring

omit [DecidableEq I] in
lemma lattice_row {a : ℝ} (ha : 0 < a) (f : I → ℤ) (hf : Function.Injective f) (i : I) :
    ∑ j, gauss a (fun k => (f k : ℝ)) i j ≤ theta a := by
  let g : I → ℤ := fun j => f i - f j
  have hg : Function.Injective g := fun _ _ h => hf (sub_right_injective h)
  have h := (lattice_summable ha).sum_le_tsum (Finset.univ.image g)
    (fun _ _ => (Real.exp_pos _).le)
  rw [Finset.sum_image hg.injOn] at h
  simpa only [g, Int.cast_sub, gauss_apply, theta] using h

omit [DecidableEq I] in
lemma lattice_dom {a : ℝ} (ha : 0 < a) (f : I → ℤ) :
    (theta a • Matrix.of (fun i j => if f i = f j then (1 : ℝ) else 0) -
      gauss a (fun i => (f i : ℝ))).PosSemidef := by
  classical
  let E := Finset.univ.image f
  let ix : I → E := fun i => ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
  let y : E → ℝ := fun k => ((k : ℤ) : ℝ)
  have hk : (gauss a y).IsHermitian := by
    apply Matrix.ext
    intro i j
    simp only [conjTranspose_apply, star_trivial, gauss_apply, sub_sq_comm (y j) (y i)]
  have hr := row_bound hk (fun _ _ => (Real.exp_pos _).le)
    (lattice_row ha (fun k : E => (k : ℤ)) Subtype.val_injective)
  have hid : (theta a • (1 : Matrix E E ℝ) - gauss a y).submatrix ix ix =
      theta a • Matrix.of (fun i j => if f i = f j then (1 : ℝ) else 0) -
      gauss a (fun i => (f i : ℝ)) := by
    ext i j
    simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ix, y, Subtype.ext_iff]
  rw [← hid]
  exact hr.submatrix ix

theorem boundary_entropy {a : ℝ} (ha : 0 < a) (f : I → ℤ) {A R : Matrix I I ℝ}
    (hA : A.PosDef) (tr : A.trace = 1) (hr : R.PosSemidef)
    (eq : A = R ⊙ gauss a (fun i => (f i : ℝ))) :
    entropy (pinch f A) ≤ entropy A + Real.log (theta a) := by
  apply entropy_pinch_bound f hA tr (zero_lt_one.trans_le (theta_ge_one ha))
  have hp := hr.hadamard (lattice_dom ha f)
  have h : R ⊙ (theta a • Matrix.of (fun i j => if f i = f j then (1 : ℝ) else 0) -
        gauss a (fun i => (f i : ℝ))) = theta a • pinch f A - A := by
    ext i j
    rw [eq, hadamard_apply, Matrix.sub_apply, Matrix.smul_apply, of_apply,
        Matrix.sub_apply, Matrix.smul_apply, pinch_apply, hadamard_apply, gauss_apply]
    by_cases hij : f i = f j <;> simp [hij]
    ring
  rwa [h] at hp

end Wave
