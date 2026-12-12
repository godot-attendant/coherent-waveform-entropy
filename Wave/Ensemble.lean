module

public import Wave.Physical
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

@[expose] public section

noncomputable section
open Matrix
open scoped Kronecker MatrixOrder

namespace Wave

/-! Spectral link to an average of projectors in any complex Hilbert space.
The vectors include the square roots of their probabilities. No assumption on
ambient dimension is needed. The coherent-state overlap specifies their Gram
matrix and is the only physical input to the last theorem. -/

open scoped InnerProductSpace

namespace Ensemble

variable {I : Type} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {A : Matrix I I ℝ}

/-- State operator assembled from probability-weighted kets. -/
def rho (v : I → H) (x : H) := ∑ j, ⟪v j, x⟫_ℂ • v j

def rotate (a : Frame A) (v : I → H) (i : I) := ∑ j, (a.U j i : ℂ) • v j
def mode (a : Frame A) (v : I → H) (i : I) :=
  (↑(Real.sqrt (a.d i)) : ℂ)⁻¹ • rotate a v i

lemma mixed_inner (a : Frame A) (v : I → H)
    (hv : ∀ i j, ⟪v i, v j⟫_ℂ = (A i j:ℂ)) (i j : I) :
    ⟪v i, rotate a v j⟫_ℂ = ↑(a.U i j * a.d j) := by
  have he := congrArg (fun M => M i j) a.act
  rw [mul_diagonal, Matrix.mul_apply] at he
  rw [← he]
  simp only [rotate, inner_sum, inner_smul_right, hv, Complex.ofReal_sum, Complex.ofReal_mul,
    mul_comm]

lemma pair_inner (a : Frame A) (v : I → H)
    (hv : ∀ i j, ⟪v i, v j⟫_ℂ = (A i j:ℂ)) (i j : I) :
    ⟪rotate a v i, rotate a v j⟫_ℂ = if i = j then (a.d j : ℂ) else 0 := by
  have he := congrArg (fun M => M i j) a.left
  simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply] at he
  conv_lhs => arg 2; rw [rotate]
  rw [sum_inner]
  simp only [inner_smul_left, Complex.conj_ofReal, mixed_inner a v hv,
    Complex.ofReal_mul, ← mul_assoc, ← Finset.sum_mul]
  have hl : (∑ k, (a.U k i:ℂ) * (a.U k j:ℂ)) = ↑(∑ k, a.U k i * a.U k j) := by
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hl, he]
  split <;> simp

lemma modes (a : Frame A) (v : I → H)
    (hv : ∀ i j, ⟪v i, v j⟫_ℂ = (A i j:ℂ)) :
    Orthonormal ℂ (mode a v) := by
  rw [orthonormal_iff_ite]
  intro i j
  simp only [mode, inner_smul_right, inner_smul_left, map_inv₀, Complex.conj_ofReal,
    pair_inner a v hv]
  by_cases h : i = j
  · subst j
    have he : (↑(Real.sqrt (a.d i)):ℂ)^2 = (a.d i:ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (a.pos i).le]
    have hn : (↑(Real.sqrt (a.d i)):ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (a.pos i)).ne'
    simp only [ite_true]
    field_simp
    exact he.symm
  · simp [h]

lemma recover (a : Frame A) (v : I → H) (j : I) :
    ∑ i, (a.U j i:ℂ) • rotate a v i = v j := by
  simp only [rotate, Finset.smul_sum, smul_smul, ← Complex.ofReal_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Complex.ofReal_sum]
  have he (k : I) : ∑ i, a.U j i * a.U k i = if j = k then (1:ℝ) else 0 := by
    simpa only [Matrix.mul_apply, transpose_apply, Matrix.one_apply] using
      congrArg (fun M => M j k) a.right
  simp [he, apply_ite Complex.ofReal, ite_smul]

lemma rho_rotate (a : Frame A) (v : I → H) (x : H) :
    rho (rotate a v) x = rho v x := by
  have he (i : I) : ⟪rotate a v i, x⟫_ℂ =
      ∑ j, (a.U j i:ℂ) * ⟪v j, x⟫_ℂ := by
    simp only [rotate, sum_inner, inner_smul_left, Complex.conj_ofReal]
  simp only [rho, he, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [mul_comm _ ⟪v j, x⟫_ℂ, mul_smul, ← Finset.smul_sum, recover]

lemma decompose (a : Frame A) (v : I → H) (x : H) :
    rho v x = ∑ i, ((a.d i:ℂ) * ⟪mode a v i, x⟫_ℂ) • mode a v i := by
  rw [← rho_rotate a]
  unfold rho
  apply Finset.sum_congr rfl
  intro i _
  simp only [mode, inner_smul_left, map_inv₀, Complex.conj_ofReal, smul_smul]
  have he : (↑(Real.sqrt (a.d i)):ℂ)^2 = (a.d i:ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (a.pos i).le]
  have hn : (↑(Real.sqrt (a.d i)):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (a.pos i)).ne'
  congr 1
  field_simp
  rw [he]

/-- The overlap hypothesis is realizable even in finite complex dimension. -/
theorem exists_realization {h : ℝ} (hh : 0 < h) (n : ℕ) :
    ∃ v : Word n → EuclideanSpace ℂ (Word n),
      ∀ i j, ⟪v i, v j⟫_ℂ = (signalGram h n i j:ℂ) := by
  obtain ⟨Z,hZ⟩ := factor_psd (signal_pd hh n).posSemidef
  let v : Word n → EuclideanSpace ℂ (Word n) :=
    fun j => WithLp.toLp 2 (fun k => (Z k j:ℂ))
  refine ⟨v, ?_⟩
  intro i j
  rw [hZ, Matrix.mul_apply, PiLp.inner_apply]
  simp only [v, RCLike.inner_apply, Complex.conj_ofReal, transpose_apply,
    Complex.ofReal_sum, Complex.ofReal_mul, mul_comm]

/-- For *any* realization of the specified overlaps, these are all nonzero
modes of the average state. The operator is zero on their orthogonal complement. -/
theorem realization_spectrum {h : ℝ} (hh : 0 < h) (n : ℕ) (v : Word n → H)
    (hv : ∀ i j, ⟪v i, v j⟫_ℂ = (signalGram h n i j:ℂ)) :
    ∃ (d : Word n → ℝ) (u : Word n → H),
      (∀ i, 0 < d i) ∧ (∑ i, d i) = 1 ∧ Orthonormal ℂ u ∧
      (∀ x, rho v x = ∑ i, ((d i:ℂ) * ⟪u i,x⟫_ℂ) • u i) ∧
      bits h n = -(∑ i, d i * Real.log (d i)) / Real.log 2 := by
  let a := spectral (signal_pd hh n)
  exact ⟨a.d, mode a v, a.pos, a.tr_eq.symm.trans (signal_trace h n),
    modes a v hv, decompose a v, by rw [bits, a.entropy_eq]⟩

/-- The usual physics convention, now for *unweighted* signal kets with the
standard real coherent overlap and a uniform average of their projectors. -/
theorem uniform_spectrum {h : ℝ} (hh : 0 < h) (n : ℕ) (v : Word n → H)
    (overlap : ∀ i j, ⟪v i,v j⟫_ℂ =
      (Real.exp (-halfDistance h 0 i.val j.val):ℂ)) :
    ∃ (d : Word n → ℝ) (u : Word n → H),
      (∀ i, 0 < d i) ∧ (∑ i, d i) = 1 ∧ Orthonormal ℂ u ∧
      (∀ x, ((2:ℂ)^n)⁻¹ • rho v x = ∑ i, ((d i:ℂ) * ⟪u i,x⟫_ℂ) • u i) ∧
      bits h n = -(∑ i, d i * Real.log (d i)) / Real.log 2 := by
  let t := (Real.sqrt ((2:ℝ)^n))⁻¹
  let w := fun i => (t:ℂ) • v i
  have ht : (t:ℂ) * (t:ℂ) = ((2:ℂ)^n)⁻¹ := by
    rw [← Complex.ofReal_mul]
    dsimp only [t]
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  have hw (i j : Word n) : ⟪w i,w j⟫_ℂ = (signalGram h n i j:ℂ) := by
    simp only [w, inner_smul_left, inner_smul_right, Complex.conj_ofReal, overlap,
      ← mul_assoc, ht, signalGram, of_apply, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    rw [div_eq_mul_inv, mul_comm]
  obtain ⟨d,u,hd,hs,ho,he,hb⟩ := realization_spectrum hh n w hw
  refine ⟨d,u,hd,hs,ho,?_,hb⟩
  intro x
  rw [← he]
  simp only [rho, w, inner_smul_left, Complex.conj_ofReal, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ht]
  congr 1
  ring

end Ensemble
end Wave
