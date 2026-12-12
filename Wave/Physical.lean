module

public import Wave.Sandwich
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

noncomputable section
open Matrix
open scoped Kronecker MatrixOrder

namespace Wave

/-! From continuous real piecewise-linear amplitudes to the finite Gram matrix.
All 2^n words are retained and start at the same amplitude. -/

open MeasureTheory

def slope (b : Bool) : ℝ := if b then 1 else -1

theorem slope_eq (b : Bool) : slope b = 2 * (up b : ℝ) - 1 := by
  cases b <;> norm_num [slope, up]

def strength (h : ℝ) : ℝ := 2*h^3/3
lemma strength_pos {h : ℝ} (hh : 0 < h) : 0 < strength h := by unfold strength; positivity

/-- Exact contribution from one pair of linear pieces to half the squared distance. -/
theorem segment_integral (h z d : ℝ) :
    (∫ t in (0:ℝ)..h, (z + t*d)^2 / 2) =
      z^2/2*h + z*d/2*h^2 + d^2/6*h^3 := by
  let F := fun t : ℝ => z^2/2*t + z*d/2*t^2 + d^2/6*t^3
  let f := fun t : ℝ => (z + t*d)^2 / 2
  have hd (t : ℝ) : HasDerivAt F (f t) t := by
    have dx := hasDerivAt_id' t
    have H := (((dx.const_mul (z^2/2)).fun_add
      ((dx.fun_pow 2).const_mul (z*d/2)))).fun_add ((dx.fun_pow 3).const_mul (d^2/6))
    unfold F f
    convert H using 1
    norm_num
    ring
  have hc : Continuous f := by unfold f; fun_prop
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable 0 h)
  simpa [F,f] using eq

/-- Direct physical specification. The parameter z tracks the initial amplitude
difference. The two words evolve at slopes ±1, continuously across each junction. -/
def halfDistance (h z : ℝ) : List Bool → List Bool → ℝ
  | b :: x, c :: y =>
    let d := slope b - slope c
    (∫ t in (0:ℝ)..h, (z + t*d)^2 / 2) + halfDistance h (z + h*d) x y
  | _, _ => 0

theorem distance_eq (h : ℝ) (z : ℤ) (x y : List Bool) :
    halfDistance h (2*h*(z:ℝ)) x y = strength h * energy z x y := by
  induction x generalizing z y with
  | nil => simp [halfDistance, energy]
  | cons b x ih =>
    cases y with
    | nil => simp [halfDistance, energy]
    | cons c y =>
      have hs : 2*h*(z : ℝ) + h*(slope b - slope c) =
          2*h*((z + up b - up c : ℤ):ℝ) := by
        rw [slope_eq, slope_eq, Int.cast_sub, Int.cast_add]
        ring
      simp only [halfDistance, energy, segment_integral, hs, ih]
      simp only [jump, strength, slope_eq, Int.cast_sub, Int.cast_add]
      ring

def signalGram (h : ℝ) (n : ℕ) : Matrix (Word n) (Word n) ℝ :=
  Matrix.of fun x y => Real.exp (-halfDistance h 0 x.val y.val) / (2:ℝ)^n

theorem signal_eq (h : ℝ) (n : ℕ) : signalGram h n = gram (strength h) n := by
  ext x y
  have he := distance_eq h 0 x.val y.val
  rw [Int.cast_zero, mul_zero] at he
  simp only [signalGram, of_apply, he, gram_apply, neg_mul, div_pow, one_pow]
  ring

theorem signal_pd {h : ℝ} (hh : 0 < h) (n : ℕ) : (signalGram h n).PosDef := by
  rw [signal_eq]
  exact gram_pd (strength_pos hh) n

@[simp] theorem signal_trace (h : ℝ) (n : ℕ) : (signalGram h n).trace = 1 := by
  rw [signal_eq, gram_trace]

/-- Entropy in bits. -/
def bits (h : ℝ) (n : ℕ) := entropy (signalGram h n) / Real.log 2

/-- A comparison entropy with an orthogonal record of the endpoint. -/
def recordedBits (h : ℝ) (n : ℕ) := entropy (pinch endpoint (signalGram h n)) / Real.log 2

theorem bits_eq (h : ℝ) (n : ℕ) : bits h n = S (strength h) n / Real.log 2 := by
  rw [bits, signal_eq, S]

theorem recorded_eq (h : ℝ) (n : ℕ) :
    recordedBits h n = T (strength h) n / Real.log 2 := by
  rw [recordedBits, signal_eq, T, marked]

theorem bits_sandwich {h : ℝ} (hh : 0 < h) :
    Sandwich (bits h) (recordedBits h) (Real.log (theta (h^3 / 2)) / Real.log 2) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ks : ∀ i, inc (bits h) i = inc (S (strength h)) i / Real.log 2 := by
    intro i; rw [inc, inc, bits_eq, bits_eq, sub_div]
  have kt : ∀ i, inc (recordedBits h) i = inc (T (strength h)) i / Real.log 2 := by
    intro i; rw [inc, inc, recorded_eq, recorded_eq, sub_div]
  have e := waveform_sandwich (strength_pos hh)
  refine ⟨by simp [bits_eq], by simp [recorded_eq], ?_, ?_, ?_, ?_⟩
  · intro i j hij
    rw [ks, ks]
    exact div_le_div_of_nonneg_right (e.lo hij) hl.le
  · intro i j hij
    rw [kt, kt]
    exact div_le_div_of_nonneg_right (e.hi hij) hl.le
  · intro i
    rw [ks, kt]
    exact div_le_div_of_nonneg_right (e.order _) hl.le
  · intro i
    rw [bits_eq, recorded_eq, ← add_div, show h^3/2 = 3*strength h/4 by unfold strength; ring]
    exact div_le_div_of_nonneg_right (e.bound _) hl.le

end Wave
