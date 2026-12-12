module

public import Wave.Extension

@[expose] public section

noncomputable section
open Matrix
open scoped Kronecker MatrixOrder

namespace Wave

/-! The two pinching operations commute. Applying one decreases the
relative entropy to the image of the other. -/

variable {I : Type} {L M : Type} [DecidableEq L] [DecidableEq M]

lemma pinch_swap (p : I → L) (q : I → M) (A : Matrix I I ℝ) :
    pinch p (pinch q A) = pinch q (pinch p A) := by
  ext i j
  by_cases h : p i = p j <;> by_cases k : q i = q j <;> simp [h,k]

lemma pinch_pullback {J : Type} (p : I → L) (g : J → I) (A : Matrix I I ℝ) :
    (pinch p A).submatrix g g = pinch (fun i => p (g i)) (A.submatrix g g) := rfl

lemma pinch_fst {J : Type} (p : I → L) (A : Matrix I I ℝ) (B : Matrix J J ℝ) :
    pinch (fun x : I × J => p x.1) (A ⊗ₖ B) = pinch p A ⊗ₖ B := by
  ext i j
  by_cases h : p i.1 = p j.1 <;> simp [kroneckerMap_apply, h]

variable [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}

def blocks (p : I → L) (k : Finset.univ.image p) :=
  diagonal (fun i => if p i = k.val then (1 : ℝ) else 0)

theorem blocks_channel (p : I → L) (A : Matrix I I ℝ) :
    channel (blocks p) A = pinch p A := by
  ext i j
  let k : Finset.univ.image p := ⟨p i, Finset.mem_image_of_mem p (Finset.mem_univ i)⟩
  rw [channel, Matrix.sum_apply, Finset.sum_eq_single k]
  · simp only [blocks, k, pinch_apply]
    by_cases h : p i = p j
    · simp [h]
    · simp [h, Ne.symm h]
  · intro l _ hl
    have hne : p i ≠ l.val := fun h => hl (Subtype.ext h.symm)
    simp [blocks, hne]
  · simp

theorem blocks_tp (p : I → L) :
    ∑ k, (blocks p k)ᵀ * blocks p k = 1 := by
  have he : pinch p (1 : Matrix I I ℝ) = 1 := by
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have h := (blocks_channel p 1).trans he
  simpa only [blocks, channel, Matrix.mul_one, diagonal_transpose] using h

/-- In terms of entropy this is a square of four pinched matrices. -/
theorem pinch_dpi (p : I → L) (q : I → M) (ha : A.PosDef) :
    entropy (pinch p (pinch q A)) - entropy (pinch q A) ≤
      entropy (pinch p A) - entropy A := by
  rw [← rel_pinch p (pinch_pd q ha), ← rel_pinch p ha, pinch_swap p q,
    ← blocks_channel q A, ← blocks_channel q (pinch p A)]
  refine data_processing _ (blocks_tp q) ha (pinch_pd p ha) ?_ ?_
  · rw [blocks_channel]
    exact pinch_pd _ ha
  · rw [blocks_channel]
    exact pinch_pd _ (pinch_pd _ ha)

end Wave
