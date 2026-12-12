module

public import Wave.Forgetting

@[expose] public section

noncomputable section
open Matrix Filter Topology
open scoped Kronecker MatrixOrder

namespace Wave

/-! A quantitative improvement of the lower entropy increment. The component
left over after removing the recorded endpoint is itself an extension
channel, so the first-sign recording cost cannot increase on this component. -/

namespace Continuation

variable {I : Type} [Fintype I] {a d : ℝ}

/-- Evaluate the one-step map on the all-ones matrix to recover its kernel.
Removing any weight below the full floor leaves a normalized positive kernel. -/
theorem remainder_kernel (ha : 0 < a) (hd : d < fullFraction a) (f : I → ℤ) :
    ∃ R : Matrix (I × Word 1) (I × Word 1) ℝ, R.PosSemidef ∧
      (∀ i, ∑ j : Word 1, R (i,j) (i,j) = 1) ∧
      ∀ A : Matrix I I ℝ, run a f A 1 = d • erased a f A + (1-d) • extend A R := by
  let J := Matrix.of fun _ _ : I => (1 : ℝ) * 1
  have hJ : J.PosSemidef := rank_one_psd (fun _ : I => 1)
  have hp : (pinch f J).PosSemidef := by
    have he : pinch f J = (1 : Matrix ℤ ℤ ℝ).submatrix f f := by
      ext i j
      simp [J, Matrix.one_apply]
    rw [he]
    exact PosSemidef.one.submatrix f
  have he : (erased a f J).PosSemidef := hp.kronecker (marked_pd ha 1).posSemidef
  have hn := sub_pos.mpr (hd.trans (fullFraction_lt ha))
  have hR : (run a f J 1 - d • erased a f J).PosSemidef := by
    have heq : run a f J 1 - d • erased a f J =
        (fullFraction a - d) • erased a f J + (run a f J 1 - fullFraction a • erased a f J) := by
      rw [sub_smul]
      abel
    rw [heq]
    exact (he.smul (sub_nonneg.mpr hd.le)).add (full_floor ha f hJ)
  refine ⟨(1-d)⁻¹ • (run a f J 1 - d • erased a f J), hR.smul (inv_pos.mpr hn).le, ?_, ?_⟩
  · intro i
    simp [run_apply, J, erased, marked_one, kroneckerMap_apply, Matrix.smul_apply, jump]
    field_simp
  · intro A
    ext x y
    simp only [extend, of_apply, run_apply, erased, J, kroneckerMap_apply, pinch_apply,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
    by_cases h : f x.1 = f y.1 <;> simp only [h, ite_true, ite_false] <;> field_simp <;> ring

variable [DecidableEq I] {A : Matrix I I ℝ} {L : Type} [DecidableEq L]

lemma cost_erased (ha : 0 < a) (f : I → ℤ) (p : I → L)
    (hA : A.PosDef) (ht : A.trace = 1) :
    cost (fun x : I × Word 1 => p x.1) (erased a f A) = cost p (pinch f A) := by
  have hp := pinch_pd f hA
  rw [cost, erased, pinch_fst, entropy_tensor (pinch_pd p hp) (marked_pd ha _)
      (by simp [ht]) (marked_trace _ _),
    entropy_tensor hp (marked_pd ha _) (by simp [ht]) (marked_trace _ _), cost]
  ring

/-- A record on the prefix interpolates between the original prefix cost
and its cost after pinching the endpoint. -/
theorem prefix_cost_step (ha : 0 < a) (hl : 0 < d) (hd : d < fullFraction a)
    (f : I → ℤ) (p : I → L) (hA : A.PosDef) (ht : A.trace = 1) :
    cost (fun x : I × Word 1 => p x.1) (run a f A 1) ≤
      d * cost p (pinch f A) + (1-d) * cost p A := by
  have hu := hd.trans (fullFraction_lt ha)
  obtain ⟨R, hR, htr, hm⟩ := remainder_kernel ha hd f
  obtain ⟨B, hB, _, hx⟩ := split_one ha hd f hA ht
  have hb : B = extend A R := by
    have he := add_left_cancel (hx.symm.trans (hm A))
    simpa only [inv_smul_smul₀ (sub_pos.mpr hu).ne'] using
      congrArg (fun M => (1-d)⁻¹ • M) he
  subst B
  have hc := cost_convex (fun x : I × Word 1 => p x.1) (erased_pd ha f hA) hB hl hu
  rw [← hx, cost_erased ha f p hA ht] at hc
  exact hc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (extension_pinch p hA hR htr hB) (sub_nonneg.mpr hu.le)))

end Continuation

/-- The lower increment gains at least the full reset fraction of the
current distance between the two increments at every step. -/
theorem step_gain {a : ℝ} (ha : 0 < a) (n : ℕ) :
    inc (S a) n + Continuation.fullFraction a * (inc (T a) n - inc (S a) n) ≤
      inc (S a) (n+1) := by
  let p := fun d : ℝ => inc (S a) n + d * (inc (T a) n - inc (S a) n)
  have hc : Continuous p := by unfold p; fun_prop
  have hl : Tendsto p (𝓝[<] (Continuation.fullFraction a)) (𝓝 (p (Continuation.fullFraction a))) :=
    hc.continuousWithinAt
  apply le_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (Continuation.fullFraction_pos ha))] with d hd hd'
  have h := Continuation.prefix_cost_step ha hd' hd endpoint first
    (gram_pd ha (n+1)) (gram_trace _ _)
  have he : cost first (gram a (n+1+1)) =
      cost (fun x : Word (n+1) × Word 1 => first x.1)
        (Continuation.run a endpoint (gram a (n+1)) 1) := by
    rw [cost_equiv (gram_pd ha _) _ (join (n+1) 1)]
    simp only [first_join (Nat.succ_pos n)]
    congr 1
    ext x y
    exact gram_join a x y
  rw [← he, ← marked, cost_G ha, cost_T ha, cost_G ha] at h
  dsimp only [p]
  linarith only [h]

end Wave
