module

public import Wave.Variation

@[expose] public section

noncomputable section
open Matrix
open scoped Kronecker MatrixOrder

namespace Wave

/-! Passage from the pointwise variational comparison to relative entropy.
Interpolate the spectral denominators, without improper integrals. -/

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {A B : Matrix I I ℝ}

namespace Frame

variable (a : Frame A) (b : Frame B)

def path (s : ℝ) : ℝ :=
  ∑ i, ∑ j, (a.coords b 1 j i) ^ 2 * a.d i *
    (Real.log (mix s (a.d i) (b.d j)) - Real.log (b.d j))

def slope (s : ℝ) : ℝ :=
  ∑ i, ∑ j, (a.coords b 1 j i) ^ 2 * a.d i *
    ((a.d i - b.d j) / mix s (a.d i) (b.d j))

theorem path_zero : a.path b 0 = 0 := by simp [path, mix]

theorem path_one : a.path b 1 = rel A B := by
  rw [a.rel_pair b]
  simp [path, mix]

theorem path_deriv {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (a.path b) (a.slope b s) s := by
  unfold path slope
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  have hm : HasDerivAt (fun t => mix t (a.d i) (b.d j)) (a.d i - b.d j) s := by
    have h := (((hasDerivAt_id' s).const_sub 1).mul_const (b.d j)).fun_add
      ((hasDerivAt_id' s).mul_const (a.d i))
    simpa only [mix, one_mul, neg_mul, neg_add_eq_sub] using! h
  exact ((hm.log (mix_pos (a.pos i) (b.pos j) hs).ne').sub_const _).const_mul _

theorem slope_identity {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (1-s) * a.slope b s = a.optimum b s - A.trace := by
  rw [← a.trace_pair b]
  unfold slope optimum
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hz := (mix_pos (a.pos i) (b.pos j) hs).ne'
  field_simp
  unfold mix
  ring

end Frame

/-- A comparison of test quadratics suffices to compare two relative entropies,
even when the matrices have different sizes. -/
theorem rel_compare {D E : Matrix J J ℝ}
    (ha : A.PosDef) (hb : B.PosDef) (hd : D.PosDef) (he : E.PosDef)
    (ht : A.trace = D.trace)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X, ∃ Y, score A B s X ≤ score D E s Y) :
    rel A B ≤ rel D E := by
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
  have h01 := hm (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num)) zero_le_one
  simpa only [F, Frame.path_zero, Frame.path_one, sub_self, sub_nonneg] using h01

theorem rel_nonneg (ha : A.PosDef) (hb : B.PosDef) (ht : A.trace = B.trace) :
    0 ≤ rel A B := by
  have h := rel_compare ha ha ha hb rfl (by
    intro s hs X
    refine ⟨1, ?_⟩
    let a := spectral ha
    have h1 := a.le_optimum a hs X
    have h2 : a.optimum a s = A.trace := by
      rw [← a.trace_pair a, Frame.optimum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : j = i
      · subst j
        have he : Frame.mix s (a.d i) (a.d i) = a.d i := by unfold Frame.mix; ring
        rw [he, div_eq_iff (a.pos i).ne']
        ring
      · simp [Frame.coords, a.left, hij]
    rw [h2] at h1
    refine h1.trans ?_
    simp only [score, transpose_one, one_mul, mul_one, ht]
    exact le_of_eq (by ring))
  simpa [rel] using h

theorem rel_mono_ref (ha : A.PosDef) (hb : B.PosDef) {C : Matrix I I ℝ}
    (hc : C.PosDef) (hbc : (B - C).PosSemidef) :
    rel A B ≤ rel A C := by
  apply rel_compare ha hb ha hc rfl
  intro s hs X
  refine ⟨X, ?_⟩
  have h := (hbc.conjTranspose_mul_mul_same X).trace_nonneg
  rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul, trace_sub,
    sub_nonneg] at h
  unfold score
  linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hs.2)]

end Wave
