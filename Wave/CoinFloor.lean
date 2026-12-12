module

public import Wave.Continuation
public import Wave.LatticeFloor
public import Wave.StrictBounds

@[expose] public section

noncomputable section
open Matrix
open scoped Kronecker MatrixOrder

namespace Wave

/-! Both parts of the binary coin contribute to the lower bound. The diagonal
part uses a Gaussian at parameter 3a. For the remaining part, equality of
the doubled label plus one bit determines the label and that bit separately. -/

namespace Continuation

variable {I : Type} {A : Matrix I I ℝ} {a : ℝ}

def coinMass (a : ℝ) := 1 - Real.exp (-(a/4))
def fraction (a : ℝ) := coinMass a * Lattice.mass (3*a)

lemma coinMass_pos (ha : 0 < a) : 0 < coinMass a :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))

lemma fraction_pos (ha : 0 < a) : 0 < fraction a :=
  mul_pos (coinMass_pos ha) (Lattice.mass_pos (by positivity))

lemma coin_floor (a : ℝ) : (coin a - coinMass a • marked a 1).PosSemidef := by
  have h : coin a - coinMass a • marked a 1 =
      (Real.exp (-(a/4))/2) • Matrix.of (fun _ _ : Word 1 => (1:ℝ)*1) := by
    ext i j
    rw [marked_one]
    simp only [coin, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, of_apply, gauss_apply,
      coinMass]
    by_cases he : i = j
    · subst j
      simp
      ring
    · simp [he, end_dist he]
      ring
  rw [h]
  exact (rank_one_psd (fun _ : Word 1 => 1)).smul (by positivity)

def erased (a : ℝ) (f : I → ℤ) (A : Matrix I I ℝ) := pinch f A ⊗ₖ marked a 1

lemma erased_pd (ha : 0 < a) (f : I → ℤ) (hA : A.PosDef) :
    (erased a f A).PosDef :=
  (pinch_pd f hA).kronecker (marked_pd ha _)

lemma erased_fixed (a : ℝ) (f : I → ℤ) (A : Matrix I I ℝ) :
    pinch (level f 1) (erased a f A) = erased a f A := by
  ext x y
  simp only [erased, pinch_apply, level, kroneckerMap_apply, marked_one]
  by_cases he : f x.1 = f y.1 <;> by_cases hx : x.2 = y.2 <;> simp [he, hx]

def fullFraction (a : ℝ) := fraction a + (1 - coinMass a) * Lattice.mass (3*a/4)

lemma doubled_label_eq (u v : ℤ) (x y : Word 1) :
    2*u + endpoint x = 2*v + endpoint y ↔ u = v ∧ x = y := by
  rw [← endpoint_inj.eq_iff]
  have h (z : Word 1) : endpoint z = 0 ∨ endpoint z = 1 := by
    obtain ⟨b,hb⟩ := singleton_word z
    cases b <;> simp [endpoint, hb, count, up]
  have hx := h x
  have hy := h y
  omega

variable [Fintype I]

lemma erased_trace (a : ℝ) (f : I → ℤ) (ht : A.trace = 1) :
    (erased a f A).trace = 1 := by
  rw [erased, trace_kronecker, marked_trace, trace_pinch, ht, one_mul]

theorem full_floor (ha : 0 < a) (f : I → ℤ) (hA : A.PosSemidef) :
    (run a f A 1 - fullFraction a • erased a f A).PosSemidef := by
  have h₁ := (hA.kronecker (coin_floor a)).hadamard
    (Lattice.lower (show 0 < 3*a/4 by positivity)
      (fun x : I × Word 1 => 2*f x.1 + endpoint x.2))
  have h₂ := ((hA.hadamard (Lattice.lower (show 0 < 3*a by positivity) f)).kronecker
    (marked_pd ha 1).posSemidef).smul (coinMass_pos ha).le
  convert h₁.add h₂ using 1
  ext x y
  rw [run_one]
  simp only [hadamard_apply, kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul, of_apply, gauss_apply, middle, erased, marked_one,
    pinch_apply, fullFraction, fraction, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
    doubled_label_eq]
  by_cases hi : x.2 = y.2
  · rw [hi]
    have he (u v w : ℝ) : -(3*a/4) * (2*u+w-(2*v+w))^2 = -(3*a)*(u-v)^2 := by ring
    rw [he]
    have hc (i : Word 1) : coin a i i = 1/2 := by simp [coin, Matrix.smul_apply]
    by_cases hf : f x.1 = f y.1 <;> simp [hc, hf] <;> ring
  · simp [hi]

end Continuation
end Wave
