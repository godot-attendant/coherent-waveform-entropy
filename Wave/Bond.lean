module

public import Wave.Entropy
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Int.Interval

@[expose] public section

noncomputable section
open Matrix

namespace Wave
namespace Bond

/-! Rows are pairs of prefix words and columns are pairs of suffix words.
The central cut is supported on matching count differences. Every possible
difference occurs, even when the two halves have length zero. -/

abbrev Difference (m : ℕ) := ↥(Finset.Icc (-(m : ℤ)) (m : ℤ))

theorem difference_card (m : ℕ) : Fintype.card (Difference m) = 2*m+1 := by
  simp only [Difference, Fintype.card_coe, Int.card_Icc]
  omega

variable {m : ℕ}

lemma endpoint_range (x : Word m) : 0 ≤ endpoint x ∧ endpoint x ≤ (m : ℤ) := by
  have h (w : List Bool) : 0 ≤ count w ∧ count w ≤ (w.length : ℤ) := by
    induction w with
    | nil => simp [count]
    | cons b w ih =>
      cases b <;> simp [count, up] <;> omega
  simpa [endpoint, x.property] using h x.val

lemma endpoint_exists {k : ℕ} (hk : k ≤ m) : ∃ x : Word m, endpoint x = (k : ℤ) := by
  have h (j : ℕ) : count (List.replicate j true) = (j : ℤ) ∧
      count (List.replicate j false) = 0 := by
    induction j with
    | zero => simp [count]
    | succ j ih => simp [List.replicate_succ, count, up, ih, add_comm]
  refine ⟨⟨List.replicate k true ++ List.replicate (m-k) false, ?_⟩, ?_⟩
  · simp [Nat.add_sub_of_le hk]
  · simp [endpoint, (h k).1, (h (m-k)).2]

def difference (p : Word m × Word m) : Difference m :=
  ⟨endpoint p.1 - endpoint p.2, Finset.mem_Icc.mpr (by
    have hx := endpoint_range p.1
    have hy := endpoint_range p.2
    omega)⟩

theorem difference_surjective (m : ℕ) : Function.Surjective (@difference m) := by
  intro d
  have hd := Finset.mem_Icc.mp d.property
  obtain ⟨x,hx⟩ := endpoint_exists (show d.val.toNat ≤ m by omega)
  obtain ⟨y,hy⟩ := endpoint_exists (show (-d.val).toNat ≤ m by omega)
  refine ⟨(x,y), Subtype.ext ?_⟩
  change endpoint x - endpoint y = d.val
  omega

/-- The central matricization of the marked word state. -/
def reshape (a : ℝ) (m : ℕ) : Matrix (Word m × Word m) (Word m × Word m) ℝ :=
  Matrix.of fun p q => marked a (m+m) (join m m (p.1,q.1)) (join m m (p.2,q.2))

def left (a : ℝ) (m : ℕ) : Matrix (Word m × Word m) (Difference m) ℝ :=
  Matrix.of fun p d => if difference p = d then gram a m p.1 p.2 else 0

def right (a : ℝ) (m : ℕ) : Matrix (Difference m) (Word m × Word m) ℝ :=
  Matrix.of fun d q => if d = difference q.swap then
    (1/2 : ℝ)^m * Real.exp (-a * energy d.val q.1.val q.2.val) else 0

lemma entry (a : ℝ) (p q : Word m × Word m) :
    reshape a m p q = gram a m p.1 p.2 * right a m (difference p) q := by
  have he : endpoint p.1 + endpoint q.1 = endpoint p.2 + endpoint q.2 ↔
      difference p = difference q.swap := by
    rw [Subtype.ext_iff]
    change _ ↔ endpoint p.1 - endpoint p.2 = endpoint q.2 - endpoint q.1
    omega
  simp only [reshape, of_apply, marked, pinch_apply, endpoint_join, gram_join, he,
    right, mul_ite, mul_zero]
  rfl

theorem factor (a : ℝ) (m : ℕ) : reshape a m = left a m * right a m := by
  ext p q
  rw [entry, Matrix.mul_apply]
  simp [left, ite_mul]

/-- One row pair per difference and the swapped column pairs form a nonsingular
diagonal submatrix. Hence the displayed factorization has minimal inner size. -/
theorem marked_rank (a : ℝ) (m : ℕ) : (reshape a m).rank = 2*m+1 := by
  classical
  rw [← difference_card m]
  apply le_antisymm
  · rw [factor]
    exact (rank_mul_le_left _ _).trans (rank_le_card_width _)
  obtain ⟨w,hw⟩ := Classical.axiomOfChoice (difference_surjective m)
  let z := fun d => reshape a m (w d) (w d).swap
  have hp (d : Difference m) : z d ≠ 0 := by
    unfold z
    rw [entry]
    simp only [right, of_apply, Prod.swap_swap, ite_true, gram_apply]
    positivity
  have hdiag : (reshape a m).submatrix w (fun d => (w d).swap) = diagonal z := by
    ext d e
    rw [submatrix_apply, diagonal_apply]
    by_cases h : d = e
    · subst e
      simp [z]
    · rw [entry]
      simp [right, hw, h]
  have h := rank_submatrix_le (reshape a m) w (fun d => (w d).swap)
  rw [hdiag, rank_diagonal] at h
  exact (Fintype.card_congr (Equiv.subtypeUnivEquiv hp)).symm.le.trans h

end Bond
end Wave
