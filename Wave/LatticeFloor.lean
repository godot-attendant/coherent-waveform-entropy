module

public import Wave.Gaussian
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

noncomputable section
open Matrix
open scoped Kronecker MatrixOrder

namespace Wave

/-! A Gaussian on integer charges dominates a fixed multiple of the kernel
of equal charges. Subtract a constant density over one full period in the
Fourier integral. This is uniform in the number and multiplicity of charges. -/

open MeasureTheory Real

namespace Lattice

theorem cosine_gaussian {b : ℝ} (hb : 0 < b) (t : ℝ) :
    (∫ x : ℝ, Real.exp (-b*x^2) * Real.cos (t*x)) =
      √(π / b) * Real.exp (-t^2 / (4*b)) := by
  let F := fun x : ℝ => Complex.exp (Complex.I * (t:ℂ) * (x:ℂ)) *
    Complex.exp (-(b:ℂ) * (x:ℂ)^2)
  have hbc : 0 < (b:ℂ).re := hb
  have hf : Integrable F := by
    have h := integrable_cexp_quadratic hbc (Complex.I * (t:ℂ)) 0
    simp only [add_zero, Complex.exp_add] at h
    simpa only [F, mul_comm] using h
  have hx (x : ℝ) : RCLike.re (F x) = Real.exp (-b*x^2) * Real.cos (t*x) := by
    change (F x).re = _
    dsimp only [F]
    rw [← Complex.exp_add, Complex.exp_re]
    simp [pow_two]
  have hy : (∫ x : ℝ, F x) = (↑(√(π / b) * Real.exp (-t^2 / (4*b))) : ℂ) := by
    rw [show (∫ x : ℝ, F x) = _ from fourierIntegral_gaussian hbc (t:ℂ)]
    rw [Complex.ofReal_mul, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity),
      Complex.ofReal_exp]
    push_cast
    rfl
  simp_rw [← hx]
  rw [integral_re hf, hy]
  rfl

lemma cosine_period (k : ℤ) :
    (∫ x : ℝ in Set.Ioc (-π) π, Real.cos ((k:ℝ) * x)) =
      if k = 0 then 2*π else 0 := by
  rw [← intervalIntegral.integral_of_le (show -π ≤ π by linarith [Real.pi_pos])]
  by_cases h : k = 0
  · simp [h]; ring
  · have hk : (k:ℝ) ≠ 0 := by exact_mod_cast h
    rw [intervalIntegral.integral_comp_mul_left Real.cos hk, integral_cos]
    simp [h, Real.sin_int_mul_pi]

def weight (b x : ℝ) : ℝ :=
  Real.exp (-b*x^2) - (Set.Ioc (-π) π).indicator (fun _ => Real.exp (-b*π^2)) x

lemma weight_nonneg {b : ℝ} (hb : 0 < b) (x : ℝ) : 0 ≤ weight b x := by
  unfold weight
  by_cases hx : x ∈ Set.Ioc (-π) π
  · rw [Set.indicator_of_mem hx, sub_nonneg, Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left (by nlinarith [hx.1, hx.2]) (neg_nonpos.mpr hb.le)
  · rw [Set.indicator_of_notMem hx, sub_zero]
    exact (Real.exp_pos _).le

lemma cos_gauss_int {b : ℝ} (hb : 0 < b) (t : ℝ) :
    Integrable (fun x : ℝ => Real.exp (-b*x^2) * Real.cos (t*x)) := by
  refine (integrable_exp_neg_mul_sq hb).mono' (by fun_prop) (Filter.Eventually.of_forall ?_)
  intro x
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

lemma cos_period_int (b t : ℝ) :
    Integrable (fun x : ℝ => (Set.Ioc (-π) π).indicator
      (fun _ => Real.exp (-b*π^2)) x * Real.cos (t*x)) := by
  simp_rw [← Set.indicator_mul_left (Set.Ioc (-π) π)
    (fun _ => Real.exp (-b*π^2)) (fun x => Real.cos (t*x))]
  exact ((show Continuous (fun x : ℝ => Real.exp (-b*π^2) * Real.cos (t*x))
    by fun_prop).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).integrable_indicator
      measurableSet_Ioc

lemma cos_int {b : ℝ} (hb : 0 < b) (t : ℝ) :
    Integrable (fun x : ℝ => weight b x * Real.cos (t*x)) := by
  simp only [weight, sub_mul]
  exact (cos_gauss_int hb t).sub (cos_period_int _ _)

lemma weight_integral {b : ℝ} (hb : 0 < b) (k : ℤ) :
    (∫ x : ℝ, weight b x * Real.cos ((k:ℝ)*x)) =
      √(π/b) * Real.exp (-(k:ℝ)^2/(4*b)) -
        Real.exp (-b*π^2) * (if k = 0 then 2*π else 0) := by
  simp only [weight, sub_mul]
  rw [integral_sub (cos_gauss_int hb _) (cos_period_int _ _), cosine_gaussian hb]
  simp_rw [← Set.indicator_mul_left (Set.Ioc (-π) π)
    (fun _ => Real.exp (-b*π^2)) (fun x => Real.cos ((k:ℝ)*x))]
  rw [integral_indicator measurableSet_Ioc, integral_const_mul, cosine_period]

variable {I : Type} [Fintype I]

/-- Entrywise integration preserves positivity. -/
lemma integral_psd (K : ℝ → Matrix I I ℝ)
    (hk : ∀ t, (K t).PosSemidef)
    (hi : ∀ i j, Integrable (fun t : ℝ => K t i j)) :
    (Matrix.of fun i j => ∫ t : ℝ, K t i j).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp only [conjTranspose_apply, star_trivial, of_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => by
      simpa using (hk t).isHermitian.apply i j)
  intro x
  have hp : 0 ≤ ∫ t : ℝ, star x ⬝ᵥ (K t) *ᵥ x :=
    integral_nonneg fun t => (hk t).dotProduct_mulVec_nonneg x
  let u := fun i j t => x i * (K t i j * x j)
  have hui (i j : I) : Integrable (u i j) := ((hi i j).mul_const _).const_mul _
  have hui' (i : I) : Integrable (fun t => ∑ j, u i j t) :=
    integrable_finsetSum _ (fun j _ => hui i j)
  have he : (∫ t, ∑ i, ∑ j, u i j t) = ∑ i, ∑ j, x i * ((∫ t, K t i j) * x j) := by
    rw [integral_finsetSum _ (fun i _ => hui' i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hui i j)]
    simp only [u, integral_const_mul, integral_mul_const]
  simp only [star_trivial, dotProduct, mulVec, of_apply, Finset.mul_sum] at hp ⊢
  exact hp.trans_eq he

def kernel (f : I → ℤ) (t : ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => Real.cos (((f i - f j : ℤ):ℝ)*t)

omit [Fintype I] in
lemma kernel_psd (f : I → ℤ) (t : ℝ) : (kernel f t).PosSemidef := by
  have he : kernel f t =
      (Matrix.of fun i j => Real.cos ((f i:ℝ)*t) * Real.cos ((f j:ℝ)*t)) +
      (Matrix.of fun i j => Real.sin ((f i:ℝ)*t) * Real.sin ((f j:ℝ)*t)) := by
    ext i j
    simp only [kernel, of_apply, Int.cast_sub, sub_mul, Real.cos_sub, Matrix.add_apply]
  rw [he]
  exact (rank_one_psd (fun i => Real.cos ((f i:ℝ)*t))).add
    (rank_one_psd (fun i => Real.sin ((f i:ℝ)*t)))

def mass (a : ℝ) := Real.exp (-(1/(4*a))*π^2) * (2*π) / √(π / (1/(4*a)))

lemma mass_pos {a : ℝ} (ha : 0 < a) : 0 < mass a := by
  unfold mass
  positivity

theorem lower {a : ℝ} (ha : 0 < a) (f : I → ℤ) :
    (gauss a (fun i => (f i:ℝ)) -
      mass a • (Matrix.of fun i j => if f i = f j then (1:ℝ) else 0)).PosSemidef := by
  let b := 1/(4*a)
  have hb : 0 < b := by dsimp [b]; positivity
  have hd : 0 < √(π/b) := by positivity
  let K := fun t => weight b t • kernel f t
  have h := integral_psd K (fun t => (kernel_psd f t).smul (weight_nonneg hb t))
    (fun i j => cos_int hb ((f i - f j : ℤ):ℝ))
  have he : (√(π/b))⁻¹ • (Matrix.of fun i j => ∫ t, K t i j) =
      gauss a (fun i => (f i:ℝ)) -
        mass a • (Matrix.of fun i j => if f i = f j then (1:ℝ) else 0) := by
    ext i j
    simp only [K, kernel, Matrix.smul_apply, smul_eq_mul, of_apply, Matrix.sub_apply,
      gauss_apply]
    rw [weight_integral hb]
    simp only [sub_eq_zero, Int.cast_sub]
    have hp (x : ℝ) : -x^2/(4*b) = -a * x^2 := by
      unfold b
      field_simp
    rw [hp]
    change _ = _ - Real.exp (-b*π^2) * (2*π) / √(π / b) * _
    by_cases h' : f i = f j <;> simp only [h', ite_true, ite_false] <;>
      field_simp
    ring
  rw [← he]
  exact h.smul (inv_nonneg.mpr hd.le)

end Lattice
end Wave
