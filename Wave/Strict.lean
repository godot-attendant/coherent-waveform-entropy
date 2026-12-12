module

public import Wave.Curvature

@[expose] public section

noncomputable section
open Matrix
open scoped Kronecker MatrixOrder

namespace Wave

/-! Strict Klein inequality and strict entropy gain when a pinching changes
the matrix. We also record the strict positivity of entropy at full rank. -/

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Matrix I I ℝ}

lemma scalar_strict {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    x - y < x * (Real.log x - Real.log y) := by
  have h := Real.log_lt_sub_one_of_pos (div_pos hy hx)
    (show y/x ≠ 1 from fun he => hxy ((div_eq_one_iff_eq hx.ne').mp he).symm)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have hmul := mul_lt_mul_of_pos_right h hx
  rw [sub_mul (y / x), div_mul_cancel₀ y hx.ne'] at hmul
  linarith

namespace Frame

variable (a : Frame A) (b : Frame B)

lemma coords_swap (i j : I) : a.coords b 1 j i = b.coords a 1 i j := by
  have h : (a.coords b 1)ᵀ = b.coords a 1 := by
    simp [coords, Matrix.transpose_mul]
  rw [← h]
  rfl

lemma trace_pair_right : ∑ i, ∑ j, (a.coords b 1 j i)^2 * b.d j = B.trace := by
  rw [Finset.sum_comm]
  simp_rw [a.coords_swap b]
  exact b.trace_pair a

lemma of_matching
    (h : ∀ i j, a.coords b 1 j i ≠ 0 → a.d i = b.d j) :
    A = B := by
  have he : diagonal b.d * (b.Uᵀ * a.U) = (b.Uᵀ * a.U) * diagonal a.d := by
    ext j i
    rw [diagonal_mul, mul_diagonal]
    by_cases hz : (b.Uᵀ * a.U) j i = 0
    · rw [hz, mul_zero, zero_mul]
    · rw [h i j (by simpa [coords] using hz), mul_comm]
  have hm : b.Uᵀ * B * a.U = b.Uᵀ * A * a.U := by
    rw [b.coact, Matrix.mul_assoc, he, Matrix.mul_assoc b.Uᵀ A, a.act, Matrix.mul_assoc]
  have hh := congrArg (fun X => b.U * X * a.Uᵀ) hm
  simp only [Matrix.mul_assoc, a.right, Matrix.mul_one] at hh
  simpa only [← Matrix.mul_assoc, b.right, Matrix.one_mul] using hh.symm

end Frame

theorem rel_strict (ha : A.PosDef) (hb : B.PosDef) (ht : A.trace = B.trace)
    (hne : A ≠ B) : 0 < rel A B := by
  let a := spectral ha
  let b := spectral hb
  have hn : ¬ ∀ i j, a.coords b 1 j i ≠ 0 → a.d i = b.d j :=
    fun h => hne (a.of_matching b h)
  push Not at hn
  obtain ⟨i₀,j₀,hz,hne'⟩ := hn
  have le (i j : I) : (a.coords b 1 j i)^2 * a.d i - (a.coords b 1 j i)^2 * b.d j ≤
      (a.coords b 1 j i)^2 * a.d i * (Real.log (a.d i) - Real.log (b.d j)) := by
    rw [← mul_sub, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    by_cases he : a.d i = b.d j
    · simp [he]
    · exact (scalar_strict (a.pos i) (b.pos j) he).le
  rw [a.rel_pair b, ← sub_self B.trace, ← ht]
  conv_lhs =>
    lhs
    rw [← a.trace_pair b]
  conv_lhs =>
    rhs
    rw [ht, ← a.trace_pair_right b]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_lt_sum ?_ ⟨i₀, Finset.mem_univ _, ?_⟩
  · intro i _
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ => le i j
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_lt_sum (fun j _ => le i₀ j) ⟨j₀, Finset.mem_univ _, ?_⟩
    rw [← mul_sub, mul_assoc]
    exact mul_lt_mul_of_pos_left (scalar_strict (a.pos i₀) (b.pos j₀) hne') (sq_pos_of_ne_zero hz)

theorem pinch_strict {L : Type} [DecidableEq L] (p : I → L) (ha : A.PosDef)
    (hne : A ≠ pinch p A) : entropy A < entropy (pinch p A) := by
  rw [← sub_pos, ← rel_pinch p ha]
  exact rel_strict ha (pinch_pd p ha) (trace_pinch p A).symm hne

theorem entropy_positive (ha : A.PosDef) (ht : A.trace = 1)
    (hc : 1 < Fintype.card I) : 0 < entropy A := by
  let a := spectral ha
  let : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp hc
  have hlt (i : I) : a.d i < 1 := by
    obtain ⟨j,hj⟩ := exists_ne i
    calc
      _ < a.d i + a.d j := lt_add_of_pos_right _ (a.pos j)
      _ = ∑ k ∈ ({i,j} : Finset I), a.d k := by simp [Ne.symm hj]
      _ ≤ ∑ k, a.d k := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun k _ _ => (a.pos k).le)
      _ = 1 := a.tr_eq.symm.trans ht
  rw [a.entropy_eq, neg_pos]
  exact Finset.sum_neg (fun i _ => mul_neg_of_pos_of_neg (a.pos i)
    (Real.log_neg (a.pos i) (hlt i))) Finset.univ_nonempty

theorem entropy_concave (ha : A.PosDef) (hb : B.PosDef) (ht : A.trace = B.trace)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    r * entropy A + (1-r) * entropy B ≤ entropy (r • A + (1-r) • B) := by
  let D := r • A + (1-r) • B
  have hd : D.PosDef := (ha.smul hr).add (hb.smul (sub_pos.mpr hr'))
  have htr : D.trace = B.trace := by
    unfold D
    rw [trace_add, trace_smul, trace_smul, ht]
    simp only [smul_eq_mul]
    ring
  have h₁ := mul_nonneg hr.le (rel_nonneg ha hd (ht.trans htr.symm))
  have h₂ := mul_nonneg (sub_nonneg.mpr hr'.le) (rel_nonneg hb hd htr.symm)
  change _ ≤ entropy D
  unfold rel at h₁ h₂
  have he : (D * mlog D).trace = r * (A * mlog D).trace + (1-r) * (B * mlog D).trace := by
    change ((r • A + (1-r) • B) * mlog D).trace = _
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, trace_add, trace_smul, trace_smul]
    rfl
  rw [entropy, entropy, entropy, he]
  linarith

end Wave
