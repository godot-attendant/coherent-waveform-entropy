module

public import Wave.Ensemble

@[expose] public section

noncomputable section
open Matrix
open scoped InnerProductSpace

namespace Wave
namespace Ensemble

/-! A finite endpoint register as a direct sum of copies of the signal space.
The preparer knows the classical word and supplies its label. No measurement
of the coherent ket is assumed. -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {h : ℝ} {n : ℕ}

abbrev Labels (n : ℕ) := ↥(Finset.univ.image (@endpoint n))
abbrev Tagged (H : Type*) [NormedAddCommGroup H] (n : ℕ) := PiLp 2 (fun _ : Labels n => H)

def label (i : Word n) : Labels n :=
  ⟨endpoint i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

def tagged (v : Word n → H) (i : Word n) : Tagged H n :=
  WithLp.toLp 2 (fun k : Labels n => if k = label i then v i else 0)

theorem tagged_inner (v : Word n → H) (i j : Word n) :
    ⟪tagged v i, tagged v j⟫_ℂ =
      if endpoint i = endpoint j then ⟪v i, v j⟫_ℂ else 0 := by
  rw [PiLp.inner_apply, Finset.sum_eq_single (label i)]
  · have eq : label i = label j ↔ endpoint i = endpoint j := Subtype.ext_iff
    simp only [tagged, WithLp.ofLp_toLp, ite_true, eq]
    split <;> simp
  · intro k _ hk
    simp [tagged,hk]
  · simp

/-- Entropy of the average state prepared with a perfectly distinguishable
endpoint register, including its full nonzero spectral decomposition. -/
theorem recorded_spectrum (hh : 0 < h) (n : ℕ) (v : Word n → H)
    (overlap : ∀ i j, ⟪v i,v j⟫_ℂ =
      (Real.exp (-halfDistance h 0 i.val j.val):ℂ)) :
    ∃ (d : Word n → ℝ) (u : Word n → Tagged H n),
      (∀ i, 0 < d i) ∧ (∑ i, d i) = 1 ∧ Orthonormal ℂ u ∧
      (∀ x, ((2:ℂ)^n)⁻¹ • rho (tagged v) x = ∑ i, ((d i:ℂ) * ⟪u i,x⟫_ℂ) • u i) ∧
      recordedBits h n = -(∑ i, d i * Real.log (d i)) / Real.log 2 := by
  let t := (Real.sqrt ((2:ℝ)^n))⁻¹
  let w := fun i => (t:ℂ) • tagged v i
  let A := pinch endpoint (signalGram h n)
  let a := spectral (pinch_pd endpoint (signal_pd hh n))
  have ht : (t:ℂ) * (t:ℂ) = ((2:ℂ)^n)⁻¹ := by
    rw [← Complex.ofReal_mul]
    dsimp only [t]
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  have hw (i j : Word n) : ⟪w i,w j⟫_ℂ = (A i j:ℂ) := by
    dsimp only [w, A]
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, tagged_inner, pinch_apply]
    split
    · simp only [overlap, ← mul_assoc, ht, signalGram, of_apply, Complex.ofReal_div,
        Complex.ofReal_pow, Complex.ofReal_ofNat]
      rw [div_eq_mul_inv, mul_comm]
    · simp
  refine ⟨a.d,mode a w,a.pos,a.tr_eq.symm.trans (by rw [trace_pinch,signal_trace]),
    modes a w hw,?_,by rw [recordedBits,a.entropy_eq]⟩
  intro x
  rw [← decompose a w]
  simp only [rho, w, inner_smul_left, Complex.conj_ofReal, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ht]
  congr 1
  ring

end Ensemble
end Wave
