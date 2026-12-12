module

public import Wave.Words
public import Wave.Extension
public import Wave.Boundary

@[expose] public section

noncomputable section
open Matrix
open scoped Kronecker MatrixOrder

namespace Wave

/-! The one-step channel and a factorization at the final endpoint. -/

variable {m n : ℕ} {a : ℝ}

/-- The endpoint count of a single sign determines the sign itself. -/
def coin (a : ℝ) : Matrix (Word 1) (Word 1) ℝ :=
  (1/2 : ℝ) • gauss (a/4) (fun i => (endpoint i : ℝ))

theorem coin_pd (ha : 0 < a) : (coin a).PosDef := by
  let r := Real.exp (-(a/4))
  have hr : 0 < r := Real.exp_pos _
  have hlt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hform : coin a =
      ((1-r)/2) • (1 : Matrix (Word 1) (Word 1) ℝ) +
        (r/2) • Matrix.of (fun _ _ : Word 1 => (1 : ℝ) * 1) := by
    ext x y
    simp only [coin, Matrix.smul_apply, smul_eq_mul, gauss_apply, Matrix.add_apply,
      Matrix.one_apply, of_apply]
    by_cases h : x = y
    · subst y
      simp
      ring
    · have he : ((endpoint x : ℝ) - endpoint y)^2 = 1 := by
        have hne := endpoint_inj.ne h
        obtain ⟨b,hb⟩ := singleton_word x
        obtain ⟨c,hc⟩ := singleton_word y
        cases b <;> cases c <;> simp_all [endpoint, count, up]
      simp only [h, ite_false, he, mul_one]
      unfold r
      ring
  rw [hform]
  exact (PosDef.one.smul (show 0 < (1-r)/2 by linarith)).add_posSemidef
    ((rank_one_psd (fun _ : Word 1 => 1)).smul (show 0 ≤ r/2 by positivity))

/-- Sum of counts at the two ends of the last step. -/
def mid (n : ℕ) (p : Word n × Word 1) : ℝ :=
  2 * (endpoint p.1 : ℝ) + (endpoint p.2 : ℝ)

/-- Twice the first count plus the terminal count. -/
def auxEnd (n : ℕ) (p : Word n × Word 1) : ℝ :=
  3 * (endpoint p.1 : ℝ) + (endpoint p.2 : ℝ)

def step (a : ℝ) (n : ℕ) :=
  ((coin a).submatrix (@Prod.snd (Word n) (Word 1)) Prod.snd) ⊙ gauss (3*a/4) (mid n)

theorem step_psd (ha : 0 < a) (n : ℕ) : (step a n).PosSemidef :=
  ((coin_pd ha).posSemidef.submatrix Prod.snd).hadamard (gauss_psd (by positivity) _)

theorem step_trace (a : ℝ) (n : ℕ) (x : Word n) :
    ∑ y : Word 1, step a n (x,y) (x,y) = 1 := by
  simp [step, coin, Matrix.smul_apply]

theorem last_cost (a : ℝ) (x y : Word n × Word 1) :
    gram a (n+1) (join n 1 x) (join n 1 y) =
      gram a n x.1 y.1 * step a n x y := by
  rw [gram_join]
  simp only [step, hadamard_apply, submatrix_apply, coin, Matrix.smul_apply,
    smul_eq_mul, gauss_apply, energy_one, pow_one, mul_assoc, ← Real.exp_add,
    mid, jump, Int.cast_sub, Int.cast_add]
  congr 3
  ring

theorem gram_extend (a : ℝ) (n : ℕ) :
    (gram a (n+1)).submatrix (join n 1) (join n 1) = extend (gram a n) (step a n) := by
  ext x y
  exact last_cost a x y

theorem gram_pd (ha : 0 < a) (n : ℕ) : (gram a n).PosDef := by
  induction n with
  | zero => rw [gram_zero]; exact PosDef.one
  | succ n ih =>
    have h : (gram a (n+1)).submatrix (join n 1) (join n 1) =
        (gram a n ⊗ₖ coin a) ⊙ gauss (3*a/4) (mid n) := by
      ext x y
      rw [submatrix_apply, last_cost, hadamard_apply, kroneckerMap_apply]
      simp only [step, hadamard_apply, submatrix_apply, mul_assoc]
    have hp := hadamard_gauss_pd (ih.kronecker (coin_pd ha))
      (show 0 ≤ (3*a/4) by positivity) (mid n)
    rw [← h] at hp
    simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using
      hp.submatrix (join n 1).symm.injective

theorem endpoint_factor (a : ℝ) (n : ℕ) :
    (gram a (n+1)).submatrix (join n 1) (join n 1) =
      (((gram a n).submatrix Prod.fst Prod.fst) ⊙ ((1/2 : ℝ) • gauss (a/4) (auxEnd n))) ⊙
        gauss (3*a/4) (fun x => (endpoint (join n 1 x) : ℝ)) := by
  ext x y
  rw [submatrix_apply, gram_join]
  simp only [hadamard_apply, submatrix_apply, Matrix.smul_apply, smul_eq_mul, gauss_apply,
    energy_one, pow_one, mul_assoc, ← Real.exp_add, auxEnd, endpoint_join, jump,
    Int.cast_sub, Int.cast_add]
  congr 3
  ring

end Wave
