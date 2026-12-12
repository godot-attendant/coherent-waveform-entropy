module

public import Wave.Strict
public import Wave.Physical

@[expose] public section

noncomputable section
open Matrix
open scoped Kronecker MatrixOrder

namespace Wave

/-! Strict rate bounds and a nonzero intercept. Only the two-letter
problem is needed, no strict form of data processing is assumed. -/

def minus : Word 1 := ⟨[false], rfl⟩
def plus : Word 1 := ⟨[true], rfl⟩

lemma end_dist {x y : Word 1} (h : x ≠ y) : ((endpoint x : ℝ) - endpoint y)^2 = 1 := by
  have hne := endpoint_inj.ne h
  obtain ⟨b,hb⟩ := singleton_word x
  obtain ⟨c,hc⟩ := singleton_word y
  cases b <;> cases c <;> simp_all [endpoint, count, up]

lemma gram_entry_pos (a : ℝ) {n : ℕ} (x y : Word n) : 0 < gram a n x y := by
  rw [gram_apply]
  positivity

variable {a : ℝ}

theorem S_one_pos (ha : 0 < a) : 0 < S a 1 :=
  entropy_positive (gram_pd ha _) (gram_trace _ _) (by rw [word_card]; decide)

theorem S_one_lt (ha : 0 < a) : S a 1 < T a 1 := by
  apply pinch_strict endpoint (gram_pd ha _)
  intro h
  have he := congrArg (fun A => A minus plus) h
  have hne : endpoint minus ≠ endpoint plus := by decide
  exact (gram_entry_pos a minus plus).ne' (by simpa only [pinch_apply, hne, ite_false] using he)

theorem T_two_lt (ha : 0 < a) : T a 2 < T a 1 + T a 1 := by
  rw [← marked_cut_entropy ha 1 1]
  apply pinch_strict _ (marked_pd ha 2)
  let x := join 1 1 (minus, plus)
  let y := join 1 1 (plus, minus)
  have hne : cut 1 1 x ≠ cut 1 1 y := by
    rw [cut_join, cut_join]
    decide
  have hend : endpoint x = endpoint y := by
    rw [endpoint_join, endpoint_join]
    decide
  intro h
  have he := congrArg (fun A => A x y) h
  exact (gram_entry_pos a x y).ne' (by
    simpa only [marked, pinch_apply, hne, hend, ite_true, ite_false] using he)

def attenuation (a : ℝ) := Real.exp (-(3*a/4))
def softened (a : ℝ) :=
  attenuation a • gram a 1 + (1 - attenuation a) • marked a 1

lemma atten_pos (a : ℝ) : 0 < attenuation a := Real.exp_pos _
lemma atten_lt (ha : 0 < a) : attenuation a < 1 :=
  Real.exp_lt_one_iff.mpr (by linarith)

lemma softened_pd (ha : 0 < a) : (softened a).PosDef :=
  ((gram_pd ha _).smul (atten_pos _)).add
    ((marked_pd ha _).smul (sub_pos.mpr (atten_lt ha)))

lemma softened_cost (ha : 0 < a) : cost endpoint (softened a) < T a 1 - S a 1 := by
  have hp : pinch endpoint (softened a) = marked a 1 := by
    ext x y
    simp only [pinch_apply, softened, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, marked]
    by_cases h : endpoint x = endpoint y <;> simp [h]
    ring
  have hc : attenuation a * S a 1 + (1 - attenuation a) * T a 1 ≤ entropy (softened a) :=
    entropy_concave (gram_pd ha _) (marked_pd ha _) (by simp) (atten_pos _) (atten_lt ha)
  rw [cost, hp]
  have hp' : entropy (marked a 1) = T a 1 := rfl
  rw [hp']
  nlinarith [mul_pos (sub_pos.mpr (atten_lt ha)) (sub_pos.mpr (S_one_lt ha))]

def auxFirst (p : Word 1 × Word 1) : ℝ :=
  (endpoint p.2 : ℝ) + 3*(endpoint p.1 : ℝ)/2

def extra (a : ℝ) := (1/2 : ℝ) • gauss a auxFirst

lemma extra_trace (a : ℝ) (x : Word 1) :
    ∑ y, extra a (x,y) (x,y) = 1 := by
  simp [extra, Matrix.smul_apply]

lemma soft_entry (a : ℝ) (x y : Word 1) :
    softened a x y = gram a 1 x y *
      Real.exp (-(3*a/4) * ((endpoint x : ℝ) - endpoint y)^2) := by
  simp only [softened, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, marked, pinch_apply]
  by_cases h : x = y
  · subst y; simp; ring
  · rw [end_dist h]
    simp only [endpoint_inj.ne h, ite_false, attenuation, mul_one]
    ring

theorem two_extend (a : ℝ) :
    (gram a (1+1)).submatrix (join 1 1) (join 1 1) = extend (softened a) (extra a) := by
  ext x y
  rw [submatrix_apply, gram_join, extend, of_apply, soft_entry]
  simp only [energy_one, pow_one, extra, Matrix.smul_apply, smul_eq_mul,
    gauss_apply, auxFirst, jump, Int.cast_sub, Int.cast_add]
  have h (u v w r : ℝ) : u * Real.exp v * (w * Real.exp r) =
      u * (w * Real.exp (v+r)) := by rw [Real.exp_add]; ring
  rw [h]
  congr 3
  ring

theorem S_two_gt (ha : 0 < a) : S a 1 + S a 1 < S a 2 := by
  have hc : cost first (gram a (1+1)) ≤ cost endpoint (softened a) := by
    rw [cost_equiv (gram_pd ha (1+1)) first (join 1 1)]
    simp only [first_one, two_extend]
    have hR : (extra a).PosSemidef :=
      (gauss_psd ha.le auxFirst).smul (show (0 : ℝ) ≤ 1/2 by norm_num)
    have hE : (extend (softened a) (extra a)).PosDef := by
      rw [← two_extend]
      exact (gram_pd ha (1+1)).submatrix (join 1 1).injective
    exact extension_pinch endpoint (softened_pd ha) hR (extra_trace a) hE
  have hn := lt_of_le_of_lt hc (softened_cost ha)
  rw [cost_G ha 1, T_one, inc] at hn
  linarith

theorem rate_strict (ha : 0 < a) : 0 < rate (S a) ∧ rate (S a) < Real.log 2 := by
  have e := waveform_sandwich ha
  have h1 := (e.bracket 0).1
  have h2 := (e.bracket 1).2
  have ht := T_two_lt ha
  simp only [inc, S_zero, T_one] at h1 h2 ht
  constructor <;> linarith [S_one_pos ha]

theorem loss_pos (ha : 0 < a) : 0 < loss (S a) := by
  have e := waveform_sandwich ha
  have h1 := (e.bracket 1).1
  have h2 := (e.residual 1).1
  simp only [inc, Nat.cast_one] at h1 h2
  linarith [S_two_gt ha]

theorem surplus_pos (ha : 0 < a) : 0 < surplus (S a) (T a) := by
  have h2 := ((waveform_sandwich ha).residual 1).2
  simp only [T_one, Nat.cast_one] at h2
  linarith [(rate_strict ha).2]

end Wave
