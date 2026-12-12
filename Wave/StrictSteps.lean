module

public import Wave.StrictBounds
public import Wave.StrictPinch

@[expose] public section

noncomputable section
open Matrix
open scoped Kronecker MatrixOrder

namespace Wave

/-! Strict rate brackets and strict concavity for the recorded entropy.
The witnesses use only words with at most one up step. -/

private def strictWord (n : ℕ) (b : Bool) : Word (n+1) :=
  ⟨b :: List.replicate n false, by simp⟩

private lemma strictWord_end (n : ℕ) (b : Bool) :
    endpoint (strictWord n b) = up b := by
  have h : count (List.replicate n false) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, count, up, ih]
  simp [endpoint, strictWord, count, h]

private lemma strictWord_sep (n : ℕ) (z : Word (n+1))
    (hz : endpoint z = endpoint (strictWord n false)) :
    first z ≠ first (strictWord n true) := by
  have hc (w : List Bool) : 0 ≤ count w := by
    induction w with
    | nil => exact le_rfl
    | cons b w ih =>
      exact add_nonneg (by cases b <;> decide : 0 ≤ up b) ih
  rw [strictWord_end] at hz
  change count z.val = 0 at hz
  change count (z.val.take 1) ≠ 1
  have he := count_append (z.val.take 1) (z.val.drop 1)
  rw [List.take_append_drop] at he
  linarith [hc (z.val.drop 1)]


theorem inc_order_strict {a : ℝ} (ha : 0 < a) (n : ℕ) :
    inc (S a) n < inc (T a) n := by
  rw [← sub_lt_sub_iff_left (Real.log 2), ← cost_G ha, ← cost_T ha]
  exact pinch_dpi_strict first endpoint (gram_pd ha (n+1))
    (strictWord n true) (strictWord n false) (gram_entry_pos a _ _) (strictWord_sep n)

theorem inc_T_strict {a : ℝ} (ha : 0 < a) (n : ℕ) :
    inc (T a) (n+1) < inc (T a) n := by
  rw [← sub_lt_sub_iff_left (Real.log 2), ← cost_T ha, ← cost_T ha]
  let x := join (n+1) 1 (strictWord n true, minus)
  let y := join (n+1) 1 (strictWord n false, plus)
  have he : endpoint x = endpoint y := by
    simp only [x, y, endpoint_join, strictWord_end]
    decide
  have hp : 0 < marked a (n+1+1) x y := by
    simp only [marked, pinch_apply, he, ite_true]
    exact gram_entry_pos a _ _
  have hs : ∀ z, cut (n+1) 1 z = cut (n+1) 1 y → first z ≠ first x := by
    intro z
    obtain ⟨w, rfl⟩ := (join (n+1) 1).surjective z
    simp only [x, y, cut_join, first_join (Nat.succ_pos n)]
    exact strictWord_sep n w.1
  have hd := pinch_dpi_strict first (cut (n+1) 1) (marked_pd ha _) x y hp hs
  refine lt_of_eq_of_lt ?_ hd
  rw [cost_equiv (pinch_pd _ (marked_pd ha _)) _ (join (n+1) 1)]
  simp only [first_join (Nat.succ_pos n), marked_split, cost, pinch_fst]
  rw [entropy_tensor (pinch_pd _ (marked_pd ha _)) (marked_pd ha _)
      (by simp) (marked_trace _ _),
    entropy_tensor (marked_pd ha _) (marked_pd ha _) (marked_trace _ _) (marked_trace _ _)]
  ring

end Wave
