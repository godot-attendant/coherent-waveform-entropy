module

public import Wave.Constants

@[expose] public section

noncomputable section
open Matrix Filter Topology
open scoped Kronecker MatrixOrder

namespace Wave

/-! A dimension-independent reset. In one step a fixed fraction of the state
can be replaced by a state with a recorded endpoint. Convexity and induction
then give an exponential estimate on information coming from an arbitrary prefix. -/

namespace Continuation

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ} {a : ℝ}

omit [DecidableEq I] in
lemma split_one (ha : 0 < a) {d : ℝ} (hd : d < fullFraction a)
    (f : I → ℤ) (hA : A.PosDef) (ht : A.trace = 1) :
    ∃ B : Matrix (I × Word 1) (I × Word 1) ℝ, B.PosDef ∧ B.trace = 1 ∧
      run a f A 1 =
        d • erased a f A + (1-d) • B := by
  let X := run a f A 1
  let P := erased a f A
  let l := fullFraction a
  have hp : P.PosDef := erased_pd ha f hA
  have htx : X.trace = 1 := (run_trace _ _ _ _).trans ht
  have htp : P.trace = 1 := erased_trace a f ht
  have hn : 0 < 1-d := sub_pos.mpr (lt_trans hd (fullFraction_lt ha))
  have hld : 0 < l-d := sub_pos.mpr hd
  have hpd : (X - d • P).PosDef := by
    have he : X - d • P = (l-d) • P + (X - l • P) := by
      rw [sub_smul]
      abel
    rw [he]
    exact (hp.smul hld).add_posSemidef (full_floor ha f hA.posSemidef)
  refine ⟨(1-d)⁻¹ • (X - d • P), hpd.smul (inv_pos.mpr hn), ?_, ?_⟩
  · rw [trace_smul, trace_sub, trace_smul, htx, htp, smul_eq_mul, smul_eq_mul, mul_one,
        inv_mul_cancel₀ hn.ne']
  · change X = d • P + (1-d) • (1-d)⁻¹ • (X - d • P)
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    abel

/-- After n+1 fresh signs, the excess recording cost due to any normalized,
full-rank prefix is bounded by a constant times (1-d)^n. -/
theorem forget_below (ha : 0 < a) {d : ℝ} (hd : d < fullFraction a) (hl : 0 < d)
    (f : I → ℤ) (hA : A.PosDef) (ht : A.trace = 1) (n : ℕ) :
    gap a f A (n+1) ≤ T a (n+1) - S a (n+1) +
      (Real.log (theta (3*a/4)) - (T a 1 - S a 1)) * (1-d)^n := by
  induction n generalizing I with
  | zero =>
    rw [pow_zero, mul_one]
    have h := gap_one ha f hA ht
    linarith
  | succ n ih =>
    have hu := lt_trans hd (fullFraction_lt ha)
    obtain ⟨B,hB,htB,hx⟩ := split_one ha hd f hA ht
    have hX := erased_pd ha f hA
    have htX := erased_trace a f ht
    have hc := gap_convex ha (level f 1) hX hB hl hu (n+1)
    have hg := gap_reset ha (level f 1) hX htX (n+1)
    rw [erased_fixed] at hg
    rw [hg] at hc
    have he := (gap_assoc ha f hA (n+1))
    rw [hx] at he
    rw [he, pow_succ]
    have hm := inc_order ha (n+1)
    unfold inc at hm
    have hb := mul_le_mul_of_nonneg_left (ih (level f 1) hB htB)
      (sub_nonneg.mpr hu.le)
    linarith only [hc, hm, hb]

/-- Let the subtracted fraction approach the full lattice bound from below.
Only a scalar polynomial goes to the limit. No singular matrices are used. -/
theorem forget (ha : 0 < a) (f : I → ℤ)
    (hA : A.PosDef) (ht : A.trace = 1) (n : ℕ) :
    gap a f A (n+1) ≤ T a (n+1) - S a (n+1) +
      (Real.log (theta (3*a/4)) - (T a 1 - S a 1)) * (1-fullFraction a)^n := by
  let p := fun d : ℝ => T a (n+1) - S a (n+1) +
    (Real.log (theta (3*a/4)) - (T a 1 - S a 1)) * (1-d)^n
  have hc : Continuous p := by unfold p; fun_prop
  have hl : Tendsto p (𝓝[<] (fullFraction a)) (𝓝 (p (fullFraction a))) :=
    hc.continuousWithinAt
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (fullFraction_pos ha))] with d hd hd'
  exact forget_below ha hd hd' f hA ht n

theorem tail_estimate (ha : 0 < a) (m n : ℕ) :
    T a (m+(n+1)) - S a (m+(n+1)) ≤ T a (n+1) - S a (n+1) +
      (Real.log (theta (3*a/4)) - (T a 1 - S a 1)) * (1-fullFraction a)^n := by
  rw [gap_words ha m]
  exact forget ha endpoint (gram_pd ha m) (gram_trace _ _) n

end Continuation
end Wave
