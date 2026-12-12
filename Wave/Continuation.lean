module

public import Wave.ConvexCost

@[expose] public section

noncomputable section
open Matrix
open scoped Kronecker MatrixOrder

namespace Wave

/-! Append a uniform binary suffix to an arbitrary finite initial system
with an integer endpoint function. Its initial state need not be a word Gram
matrix. This extra freedom makes induction after a mixture decomposition possible. -/

namespace Continuation

variable {I : Type} {A : Matrix I I ℝ} {a : ℝ} {n : ℕ}

def level (f : I → ℤ) (n : ℕ) (i : I × Word n) : ℤ := f i.1 + endpoint i.2

def run (a : ℝ) (f : I → ℤ) (A : Matrix I I ℝ) (n : ℕ) : Matrix (I × Word n) (I × Word n) ℝ :=
  Matrix.of fun x y => A x.1 y.1 * ((1/2 : ℝ)^n *
    Real.exp (-a * energy (f x.1 - f y.1) x.2.val y.2.val))

lemma run_apply (a : ℝ) (f : I → ℤ) (A : Matrix I I ℝ) (x y : I × Word n) :
    run a f A n x y = A x.1 y.1 * ((1/2 : ℝ)^n *
      Real.exp (-a * energy (f x.1 - f y.1) x.2.val y.2.val)) := rfl

lemma run_mix (a : ℝ) (f : I → ℤ) (A B : Matrix I I ℝ) (p : ℝ) (n : ℕ) :
    run a f (p • A + (1-p) • B) n =
      p • run a f A n + (1-p) • run a f B n := by
  ext x y
  simp only [run_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Splitting off the first letter of a nonempty suffix. -/
def reassociate (I : Type) (n : ℕ) :
    ((I × Word 1) × Word n) ≃ I × Word (1+n) :=
  (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (join 1 n))

lemma level_assoc (f : I → ℤ) (x : (I × Word 1) × Word n) :
    level f (1+n) (reassociate I n x) = level (level f 1) n x := by
  change f x.1.1 + endpoint (join 1 n (x.1.2,x.2)) = f x.1.1 + endpoint x.1.2 + endpoint x.2
  rw [endpoint_join, add_assoc]

lemma run_assoc (a : ℝ) (f : I → ℤ) (A : Matrix I I ℝ) (n : ℕ) :
    (run a f A (1+n)).submatrix (reassociate I n) (reassociate I n) =
      run a (level f 1) (run a f A 1) n := by
  ext x y
  change run a f A (1+n) (x.1.1, join 1 n (x.1.2,x.2)) (y.1.1, join 1 n (y.1.2,y.2)) = _
  have h : f x.1.1 - f y.1.1 + count x.1.2.val - count y.1.2.val =
      level f 1 x.1 - level f 1 y.1 := by unfold level endpoint; ring
  simp only [run_apply, join_val, energy_append _ _ _ _ _ (x.1.2.property.trans y.1.2.property.symm),
    h, pow_add, mul_add, Real.exp_add]
  ring

def middle (f : I → ℤ) (x : I × Word 1) : ℝ := 2 * (f x.1:ℝ) + (endpoint x.2:ℝ)
def side (f : I → ℤ) (x : I × Word 1) : ℝ := 3 * (f x.1:ℝ) + (endpoint x.2:ℝ)

lemma run_one (a : ℝ) (f : I → ℤ) (A : Matrix I I ℝ) :
    run a f A 1 = (A ⊗ₖ coin a) ⊙ gauss (3*a/4) (middle f) := by
  ext x y
  simp only [run_apply, energy_one, coin, hadamard_apply, kroneckerMap_apply,
    Matrix.smul_apply, smul_eq_mul, gauss_apply, pow_one, mul_assoc, ← Real.exp_add,
    middle, jump, Int.cast_sub, Int.cast_add]
  congr 3
  ring

def core (a : ℝ) (f : I → ℤ) (A : Matrix I I ℝ) :=
  (A.submatrix Prod.fst Prod.fst) ⊙ ((1/2 : ℝ) • gauss (a/4) (side f))

lemma run_end (a : ℝ) (f : I → ℤ) (A : Matrix I I ℝ) :
    run a f A 1 = core a f A ⊙ gauss (3*a/4) (fun x => (level f 1 x:ℝ)) := by
  ext x y
  simp only [run_apply, energy_one, core, hadamard_apply, submatrix_apply,
    Matrix.smul_apply, smul_eq_mul, gauss_apply, pow_one, mul_assoc, ← Real.exp_add,
    side, level, jump, Int.cast_sub, Int.cast_add]
  congr 3
  ring

lemma core_psd (ha : 0 < a) (f : I → ℤ) (hA : A.PosDef) : (core a f A).PosSemidef :=
  (hA.posSemidef.submatrix _).hadamard ((gauss_psd (by positivity) _).smul (by norm_num))

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
lemma run_trace (a : ℝ) (f : I → ℤ) (A : Matrix I I ℝ) (n : ℕ) :
    (run a f A n).trace = A.trace := by
  simp only [trace, diag_apply, Fintype.sum_prod_type, run_apply, sub_self, energy_self,
    mul_zero, Real.exp_zero, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    word_card, Nat.cast_pow, Nat.cast_ofNat]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, mul_comm _ (A i i), mul_assoc, ← mul_pow]
  norm_num

lemma one_pd (ha : 0 < a) (f : I → ℤ) (hA : A.PosDef) : (run a f A 1).PosDef := by
  rw [run_one]
  exact hadamard_gauss_pd (hA.kronecker (coin_pd ha)) (by positivity) _

lemma run_pd (ha : 0 < a) (f : I → ℤ) (hA : A.PosDef) (n : ℕ) : (run a f A n).PosDef := by
  induction n generalizing I with
  | zero =>
    have he : run a f A 0 = A ⊗ₖ gram a 0 := by
      ext x y
      rw [run_apply, kroneckerMap_apply, gram_apply, List.eq_nil_of_length_eq_zero x.2.property]
      simp [energy]
    rw [he]
    exact hA.kronecker (gram_pd ha _)
  | succ n ih =>
    rw [Nat.add_comm n 1]
    have hp := ih (level f 1) (one_pd ha f hA)
    rw [← run_assoc] at hp
    simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using
      hp.submatrix (reassociate I n).symm.injective

def gap (a : ℝ) (f : I → ℤ) (A : Matrix I I ℝ) (n : ℕ) :=
  cost (level f n) (run a f A n)

lemma gap_assoc (ha : 0 < a) (f : I → ℤ) (hA : A.PosDef) (n : ℕ) :
    gap a f A (n+1) = gap a (level f 1) (run a f A 1) n := by
  rw [Nat.add_comm n 1, gap, cost_equiv (run_pd ha f hA _) _ (reassociate I n), run_assoc]
  simp only [level_assoc, gap]

lemma gap_one (ha : 0 < a) (f : I → ℤ) (hA : A.PosDef) (ht : A.trace = 1) :
    gap a f A 1 ≤ Real.log (theta (3*a/4)) := by
  have h := boundary_entropy (show 0 < 3*a/4 by positivity) (level f 1) (one_pd ha f hA)
    ((run_trace _ _ _ _).trans ht) (core_psd ha f hA) (run_end _ _ _)
  unfold gap cost
  linarith

lemma gap_reset (ha : 0 < a) (f : I → ℤ) (hA : A.PosDef) (ht : A.trace = 1) (n : ℕ) :
    gap a f (pinch f A) n = T a n - S a n := by
  have hR : run a f (pinch f A) n = (pinch f A) ⊗ₖ gram a n := by
    ext x y
    rw [run_apply, kroneckerMap_apply, pinch_apply]
    by_cases h : f x.1 = f y.1
    · simp only [h, sub_self, ite_true, gram_apply]
    · simp [h]
  have hP : pinch (level f n) (pinch f A ⊗ₖ gram a n) =
      pinch f A ⊗ₖ marked a n := by
    ext x y
    simp only [pinch_apply, level, marked, kroneckerMap_apply]
    by_cases h : f x.1 = f y.1
    · simp [h, mul_ite]
    · simp [h]
  have hp := pinch_pd f hA
  have ht' := (trace_pinch f A).trans ht
  rw [gap, cost, hR, hP, entropy_tensor hp (marked_pd ha _) ht' (marked_trace _ _),
    entropy_tensor hp (gram_pd ha _) ht' (gram_trace _ _), T, S]
  ring

lemma gap_convex {B : Matrix I I ℝ} (ha : 0 < a) (f : I → ℤ)
    (hA : A.PosDef) (hB : B.PosDef) {p : ℝ} (hp : 0 < p) (hp' : p < 1) (n : ℕ) :
    gap a f (p • A + (1-p) • B) n ≤ p * gap a f A n + (1-p) * gap a f B n := by
  unfold gap
  rw [run_mix]
  exact cost_convex _ (run_pd ha f hA n) (run_pd ha f hB n) hp hp'

lemma gap_words (ha : 0 < a) (m n : ℕ) :
    T a (m+n) - S a (m+n) = gap a endpoint (gram a m) n := by
  change cost endpoint (gram a (m+n)) = _
  rw [cost_equiv (gram_pd ha _) _ (join m n)]
  have h : (gram a (m+n)).submatrix (join m n) (join m n) = run a endpoint (gram a m) n := by
    ext x y
    exact gram_join a x y
  rw [h, gap]
  simp only [endpoint_join]
  rfl

end Continuation
end Wave
