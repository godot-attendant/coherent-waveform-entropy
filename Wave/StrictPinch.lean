module

public import Wave.ConvexCost

@[expose] public section

noncomputable section
open Matrix
open scoped MatrixOrder

namespace Wave

/-! A strict form of data processing when the two records have a missing
joint label. The test quadratic has a strict improvement at interpolation
parameter zero. Its derivative comparison then gives strict entropy loss. -/

/-- The score comparison can be strict at just the initial parameter.
If the final relative entropies agreed, the monotone difference of their
interpolating paths would be constant, contradicting its positive initial slope. -/
theorem rel_compare_strict {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B : Matrix I I ℝ} {D E : Matrix J J ℝ}
    (ha : A.PosDef) (hb : B.PosDef) (hd : D.PosDef) (he : E.PosDef)
    (ht : A.trace = D.trace)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X, ∃ Y, score A B s X ≤ score D E s Y)
    (hzero : ∀ X, ∃ Y, score A B 0 X < score D E 0 Y) :
    rel A B < rel D E := by
  let a := spectral ha
  let b := spectral hb
  let d := spectral hd
  let e := spectral he
  let F := fun s => d.path e s - a.path b s
  let G := fun s => d.slope e s - a.slope b s
  have hf : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (G s) s :=
    fun _ hs => (d.path_deriv e hs).sub (a.path_deriv b hs)
  have hm : MonotoneOn F (Set.Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := G) (convex_Icc _ _)
    · exact fun s hs => (hf s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hf s (interior_subset hs)).hasDerivWithinAt
    intro s hs
    have hi := interior_subset hs
    rw [interior_Icc] at hs
    obtain ⟨X, hx⟩ := a.optimal b hi
    obtain ⟨Y, hy⟩ := h s hi X
    have hq := hy.trans (d.le_optimum e hi Y)
    rw [hx] at hq
    dsimp only [G]
    rw [sub_nonneg]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hs.2)
    rw [a.slope_identity b hi, d.slope_identity e hi, ht]
    linarith
  have h₀ : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h₁ : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hg : 0 < G 0 := by
    obtain ⟨X, hx⟩ := a.optimal b h₀
    obtain ⟨Y, hy⟩ := hzero X
    have hq := hy.trans_le (d.le_optimum e h₀ Y)
    rw [hx] at hq
    dsimp only [G]
    linarith only [a.slope_identity b h₀, d.slope_identity e h₀, ht, hq]
  have hstrict : F 0 < F 1 := by
    by_contra! hle
    have hc : HasDerivWithinAt F 0 (Set.Icc 0 1) 0 := by
      apply (hasDerivWithinAt_const (0 : ℝ) (Set.Icc 0 1) (F 0)).congr _ rfl
      intro s hs
      exact le_antisymm ((hm hs h₁ hs.2).trans hle) (hm h₀ hs hs.1)
    have hu := uniqueDiffOn_Icc (show (0 : ℝ) < 1 from zero_lt_one) 0 h₀
    exact hg.ne (hu.eq_deriv _ hc (hf 0 h₀).hasDerivWithinAt)
  simpa only [F, Frame.path_zero, Frame.path_one, sub_self, sub_pos] using hstrict

/-- An entry absent from B * Y can improve the score when s = 0.
The perturbation has gain (A x y)^2 / (B x x). -/
private lemma improve_zero {I : Type} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℝ} (ha : A.PosDef) (hb : B.PosDef)
    (Y : Matrix I I ℝ) (x y : I) (hxy : 0 < A x y) (hzero : (B * Y) x y = 0) :
    ∃ Z, score A B 0 Y < score A B 0 Z := by
  let t := A x y / B x x
  have hbxx : 0 < B x x := hb.diag_pos
  have ht : 0 < t := div_pos hxy hbxx
  have ht' : B x x * t = A x y := mul_div_cancel₀ _ hbxx.ne'
  have ha' : A y x = A x y := by simpa using ha.isHermitian.apply x y
  have hb' : Bᵀ = B := by simpa using hb.isHermitian.eq
  have hz : (Yᵀ * B) y x = 0 := by
    rw [← hb', ← Matrix.transpose_mul, transpose_apply, hzero]
  let E := Matrix.single x y t
  have hl : (E * A).trace = t * A x y := by
    dsimp only [E]
    rw [trace_single_mul, smul_eq_mul, ha']
  have hr : (Eᵀ * B * E).trace = t * A x y := by
    dsimp only [E]
    rw [Matrix.mul_assoc, transpose_single, trace_single_mul, smul_eq_mul,
      mul_single_apply_same, ht']
  have h₁ : (Eᵀ * B * Y).trace = 0 := by
    dsimp only [E]
    rw [Matrix.mul_assoc, transpose_single, trace_single_mul, smul_eq_mul, hzero, mul_zero]
  have h₂ : (Yᵀ * B * E).trace = 0 := by
    dsimp only [E]
    rw [trace_mul_comm, trace_single_mul, smul_eq_mul, hz, mul_zero]
  refine ⟨Y + E, ?_⟩
  simp only [score, Matrix.add_mul, Matrix.mul_add, transpose_add, trace_add, hl, hr, h₁, h₂]
  linarith only [mul_pos ht hxy]

/-- Pulling the output test matrix through a pinching just pinches its entries. -/
private lemma pinch_score_le {I M : Type} [Fintype I] [DecidableEq I] [DecidableEq M]
    {A B : Matrix I I ℝ} (q : I → M) (ha : A.PosDef) (hb : B.PosDef)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (X : Matrix I I ℝ) :
    score (pinch q A) (pinch q B) s X ≤ score A B s (pinch q X) := by
  let V := blocks q
  have hv := blocks_tp q
  have hq : pull V X = pinch q X := by
    rw [← blocks_channel]
    simp only [V, pull, channel, blocks, diagonal_transpose]
  have h₁ := trace_square_le V hv ha.posSemidef X
  have h₂ := trace_square_le V hv hb.posSemidef Xᵀ
  rw [← pull_transpose, transpose_transpose, transpose_transpose] at h₂
  rw [← hq, ← blocks_channel q A, ← blocks_channel q B]
  change score (channel V A) (channel V B) s X ≤ score A B s (pull V X)
  rw [score, score, trace_pull, trace_mul_cycle Xᵀ, trace_mul_cycle (pull V X)ᵀ]
  linarith only [mul_le_mul_of_nonneg_left h₁ hs.1,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hs.2)]

/-- Recording q strictly reduces the cost of recording p if a positive entry
joins x to a q-block containing no occurrence of p x. -/
theorem pinch_dpi_strict {I L M : Type} [Fintype I] [DecidableEq I] [DecidableEq L] [DecidableEq M]
    {A : Matrix I I ℝ} (p : I → L) (q : I → M) (ha : A.PosDef) (x y : I)
    (hxy : 0 < A x y) (hsep : ∀ z, q z = q y → p z ≠ p x) :
    cost p (pinch q A) < cost p A := by
  have hb := pinch_pd p ha
  unfold cost
  rw [← rel_pinch p (pinch_pd q ha), ← rel_pinch p ha, pinch_swap p q]
  apply rel_compare_strict (pinch_pd q ha) (pinch_pd q hb) ha hb (trace_pinch q A)
  · exact fun _ hs X => ⟨pinch q X, pinch_score_le q ha hb hs X⟩
  intro X
  have hz : (pinch p A * pinch q X) x y = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro z _
    by_cases h : q z = q y
    · simp [Ne.symm (hsep z h)]
    · simp [h]
  obtain ⟨Z,hZ⟩ := improve_zero ha hb (pinch q X) x y hxy hz
  exact ⟨Z, (pinch_score_le q ha hb (Set.left_mem_Icc.mpr zero_le_one) X).trans_lt hZ⟩

end Wave
