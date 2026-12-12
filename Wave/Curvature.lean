module

public import Wave.Entropy

@[expose] public section

noncomputable section
open Matrix
open scoped Kronecker MatrixOrder

namespace Wave

/-! Lower and upper bounds on the entropy rate from blocks of lengths n and n+1. -/

def inc (f : ℕ → ℝ) (n : ℕ) : ℝ := f (n+1) - f n

def cost {I L : Type} [Fintype I] [DecidableEq I] [DecidableEq L]
    (p : I → L) (A : Matrix I I ℝ) : ℝ := entropy (pinch p A) - entropy A

variable {a : ℝ}

theorem cost_equiv {I J L : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [DecidableEq L] {A : Matrix I I ℝ} (h : A.PosDef)
    (p : I → L) (e : J ≃ I) :
    cost p A = cost (fun x => p (e x)) (A.submatrix e e) := by
  rw [cost, cost, ← pinch_pullback, entropy_equiv (pinch_pd p h), entropy_equiv h]

theorem cost_G (ha : 0 < a) (n : ℕ) :
    cost first (gram a (n+1)) = Real.log 2 - inc (S a) n := by
  rw [cost, first_gram_entropy ha, inc, S]
  unfold S
  ring

theorem cost_T (ha : 0 < a) (n : ℕ) :
    cost first (marked a (n+1)) = Real.log 2 - inc (T a) n := by
  rw [cost, first_marked_entropy ha, inc, T]
  unfold T
  ring

theorem inc_S_mono (ha : 0 < a) : Monotone (inc (S a)) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [← sub_le_sub_iff_left (Real.log 2), ← cost_G ha, ← cost_G ha]
  rw [cost_equiv (gram_pd ha _) _ (join (n+1) 1)]
  simp only [first_join (Nat.succ_pos n), gram_extend]
  apply extension_pinch first (gram_pd ha _) (step_psd ha _) (step_trace a _)
  rw [← gram_extend]
  exact (gram_pd ha _).submatrix (join _ _).injective

theorem inc_order (ha : 0 < a) (n : ℕ) : inc (S a) n ≤ inc (T a) n := by
  rw [← sub_le_sub_iff_left (Real.log 2), ← cost_G ha, ← cost_T ha]
  exact pinch_dpi first endpoint (gram_pd ha _)

theorem inc_T_anti (ha : 0 < a) : Antitone (inc (T a)) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [← sub_le_sub_iff_left (Real.log 2), ← cost_T ha, ← cost_T ha]
  have hd : cost first (pinch (cut (n+1) 1) (marked a (n+1+1))) ≤
      cost first (marked a (n+1+1)) :=
    pinch_dpi _ _ (marked_pd ha _)
  apply le_trans _ hd
  rw [cost_equiv (pinch_pd _ (marked_pd ha _)) _ (join (n+1) 1)]
  simp only [first_join (Nat.succ_pos n), marked_split, cost, pinch_fst]
  rw [entropy_tensor (pinch_pd _ (marked_pd ha _)) (marked_pd ha _)
      (by simp) (marked_trace _ _),
    entropy_tensor (marked_pd ha _) (marked_pd ha _) (marked_trace _ _) (marked_trace _ _)]
  linarith

end Wave
