module

public import Wave.Bond
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

noncomputable section
open Matrix

namespace Wave
namespace Bond

/-! The unrecorded word state also has central rank 2m+1. Starting the
suffix at offset d changes its exponent by a quadratic in d. We exhibit
a square submatrix that is a Vandermonde matrix up to diagonal scaling. -/

variable {m : ℕ} {a : ℝ}

/-- Sum of the up-step counts at both ends of every segment. -/
def area : List Bool → ℤ
  | [] => 0
  | b :: x => (2 * (x.length : ℤ) + 1) * up b + area x

lemma energy_shift_aux (d z : ℤ) (x y : List Bool) (hlen : x.length = y.length) :
    energy (z + d) x y = energy z x y + 3 * (x.length : ℝ) * (d : ℝ)^2 +
      3 * (d : ℝ) * ((2 * (x.length : ℤ) * z + (area x - area y) : ℤ) : ℝ) := by
  induction x generalizing z y with
  | nil => simp [energy, area, List.eq_nil_of_length_eq_zero hlen.symm]
  | cons b x ih =>
    cases y with
    | nil => simp at hlen
    | cons c y =>
      have h : x.length = y.length := Nat.succ.inj hlen
      have hz : z + d + up b - up c = z + up b - up c + d := by ring
      simp only [energy, hz, ih _ _ h, area, List.length_cons, ← h, jump]
      push_cast
      ring

theorem energy_shift (d : ℤ) (u v : Word m) :
    energy d u.val v.val = energy 0 u.val v.val + 3 * (m : ℝ) * (d : ℝ)^2 +
      3 * (d : ℝ) * ((area u.val - area v.val : ℤ) : ℝ) := by
  simpa only [zero_add, u.property, mul_zero] using
    energy_shift_aux d 0 u.val v.val (u.property.trans v.property.symm)

def oddWeight (k : ℕ) : ℤ := if k = 0 then 0 else 2 * (k : ℤ) - 1

/-- One up step with k-1 remaining signs contributes 2k-1. -/
lemma area_exists {k : ℕ} (hk : k ≤ m) : ∃ u : Word m, area u.val = oddWeight k := by
  have h (j : ℕ) (x : List Bool) :
      area (List.replicate j false ++ x) = area x := by
    induction j with
    | zero => simp
    | succ j ih => simp [List.replicate_succ, area, up, ih]
  have hz (j : ℕ) : area (List.replicate j false) = 0 := by
    simpa [area] using h j []
  cases k with
  | zero => exact ⟨⟨List.replicate m false, by simp⟩, hz m⟩
  | succ k =>
    refine ⟨⟨List.replicate (m-(k+1)) false ++ true :: List.replicate k false, ?_⟩, ?_⟩
    · simp
      omega
    · simp only [h, area, List.length_replicate, hz]
      simp [oddWeight, up]
      omega

def signedWeight (z : ℤ) := oddWeight z.toNat - oddWeight (-z).toNat

lemma signedWeight_injective : Function.Injective signedWeight := by
  intro i j h
  simp only [signedWeight, oddWeight] at h
  split_ifs at h <;> omega

lemma signed_area_exists (d : Difference m) :
    ∃ q : Word m × Word m, area q.1.val - area q.2.val = signedWeight d.val := by
  have hd := Finset.mem_Icc.mp d.property
  obtain ⟨u,hu⟩ := area_exists (show d.val.toNat ≤ m by omega)
  obtain ⟨v,hv⟩ := area_exists (show (-d.val).toNat ≤ m by omega)
  exact ⟨(u,v), congrArg₂ (· - ·) hu hv⟩

/-- Reshape the unrecorded Gram matrix across its central cut. -/
def unmarked (a : ℝ) (m : ℕ) : Matrix (Word m × Word m) (Word m × Word m) ℝ :=
  Matrix.of fun p q => gram a (m+m) (join m m (p.1,q.1)) (join m m (p.2,q.2))

def unmarkedRight (a : ℝ) (m : ℕ) : Matrix (Difference m) (Word m × Word m) ℝ :=
  Matrix.of fun d q => (1/2 : ℝ)^m * Real.exp (-a * energy d.val q.1.val q.2.val)

theorem unmarked_factor (a : ℝ) (m : ℕ) : unmarked a m = left a m * unmarkedRight a m := by
  ext p q
  rw [unmarked, of_apply, gram_join, Matrix.mul_apply]
  simp [left, ite_mul, unmarkedRight, difference]

abbrev Index (m : ℕ) := Fin (2*m+1)

def offset (i : Index m) : Difference m :=
  ⟨(i.val : ℤ) - m, Finset.mem_Icc.mpr (by have hi := i.isLt; omega)⟩

def node (a : ℝ) (i : Index m) : ℝ :=
  Real.exp (-3*a * (signedWeight (offset i).val : ℝ))

lemma node_injective (ha : 0 < a) (m : ℕ) : Function.Injective (@node m a) := by
  intro i j h
  have h₁ := mul_left_cancel₀ (show -3*a ≠ 0 from mul_ne_zero (by norm_num) ha.ne')
    (Real.exp_injective h)
  have h₂ : signedWeight (offset i).val = signedWeight (offset j).val := by exact_mod_cast h₁
  have h₃ := signedWeight_injective h₂
  simp only [offset] at h₃
  apply Fin.ext
  omega

def rowScale (a : ℝ) (i : Index m) (p : Word m × Word m) :=
  gram a m p.1 p.2 * Real.exp (-a * (3 * (m : ℝ) * ((offset i).val : ℝ)^2))

def colScale (a : ℝ) (j : Index m) (q : Word m × Word m) :=
  gram a m q.1 q.2 * Real.exp (3*a*(m : ℝ) * (signedWeight (offset j).val : ℝ))

lemma scaled_entry (a : ℝ) (i j : Index m) (p q : Word m × Word m)
    (hp : difference p = offset i) (hq : area q.1.val - area q.2.val = signedWeight (offset j).val) :
    unmarked a m p q = rowScale a i p * node a j ^ i.val * colScale a j q := by
  have hd : endpoint p.1 - endpoint p.2 = (offset i).val := congrArg Subtype.val hp
  rw [unmarked, of_apply, gram_join, hd, energy_shift, hq, rowScale, colScale, node,
    ← Real.exp_nat_mul]
  have he : (↑i.val : ℝ) - m = ((offset i).val : ℝ) := by simp [offset]
  have hx (x s : ℝ) :
      Real.exp (-a * (x + 3*(m : ℝ)*((offset i).val : ℝ)^2 + 3*((offset i).val : ℝ)*s)) =
        Real.exp (-a * x) * Real.exp (-a * (3*(m : ℝ)*((offset i).val : ℝ)^2)) *
        Real.exp ((i.val : ℝ) * (-3*a*s)) * Real.exp (3*a*(m : ℝ)*s) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← he]
    congr 1
    ring
  rw [hx, gram_apply a m q.1 q.2]
  ring

/-- The selected minor is the transpose Vandermonde with positive scalings. -/
theorem unmarked_minor (ha : 0 < a) (m : ℕ) :
    ∃ p q : Index m → Word m × Word m, ((unmarked a m).submatrix p q).det ≠ 0 := by
  obtain ⟨p,hp⟩ := Classical.axiomOfChoice
    (fun i : Index m => difference_surjective m (offset i))
  obtain ⟨q,hq⟩ := Classical.axiomOfChoice
    (fun j : Index m => signed_area_exists (offset j))
  refine ⟨p,q,?_⟩
  let r := fun i => rowScale a i (p i)
  let c := fun j => colScale a j (q j)
  have hm : (unmarked a m).submatrix p q =
      diagonal r * (vandermonde (@node m a))ᵀ * diagonal c := by
    ext i j
    rw [submatrix_apply, mul_diagonal, diagonal_mul, transpose_apply, vandermonde_apply]
    exact scaled_entry a i j (p i) (q j) (hp i) (hq j)
  rw [hm, det_mul, det_mul, det_transpose, det_diagonal, det_diagonal]
  have hr : (∏ i, r i) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    simp only [r, rowScale, gram_apply]
    positivity
  have hc : (∏ j, c j) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    simp only [c, colScale, gram_apply]
    positivity
  exact mul_ne_zero (mul_ne_zero hr (det_vandermonde_ne_zero_iff.mpr (node_injective ha m))) hc

theorem unmarked_rank (ha : 0 < a) (m : ℕ) : (unmarked a m).rank = 2*m+1 := by
  apply le_antisymm
  · rw [unmarked_factor, ← difference_card m]
    exact (rank_mul_le_left _ _).trans (rank_le_card_width _)
  obtain ⟨p,q,h⟩ := unmarked_minor ha m
  have hr := rank_submatrix_le (unmarked a m) p q
  rw [rank_of_det_ne_zero h, Fintype.card_fin] at hr
  exact hr

end Bond
end Wave
