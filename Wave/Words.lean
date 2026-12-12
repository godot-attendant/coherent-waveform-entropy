module

public import Wave.Gaussian
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.Vector.Basic

@[expose] public section

noncomputable section
open Matrix
open scoped Kronecker MatrixOrder

namespace Wave

/-! Equal-weight, free-endpoint binary words. At time i h, p up steps
give amplitude h(2p - i). Count differences therefore measure amplitude
differences in units of 2h. -/

abbrev Word (n : ℕ) := List.Vector Bool n

theorem word_card (n : ℕ) : Fintype.card (Word n) = 2^n := by
  rw [Fintype.card_congr (Equiv.vectorEquivFin Bool n)]
  simp

def join (m n : ℕ) : (Word m × Word n) ≃ Word (m + n) where
  toFun v := ⟨v.1.val ++ v.2.val, by simp [v.1.property, v.2.property]⟩
  invFun w := (⟨w.val.take m, by simp [w.property]⟩, ⟨w.val.drop m, by simp [w.property]⟩)
  left_inv := by
    rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    apply Prod.ext <;> apply Subtype.ext
    · change (x ++ y).take m = x
      rw [← hx, List.take_left]
    · change (x ++ y).drop m = y
      rw [← hx, List.drop_left]
  right_inv w := Subtype.ext (List.take_append_drop m w.val)

@[simp] lemma join_val {m n : ℕ} (p : Word m × Word n) :
    (join m n p).val = p.1.val ++ p.2.val := rfl

def up : Bool → ℤ := fun b => if b then 1 else 0
def count : List Bool → ℤ
  | [] => 0
  | b :: w => up b + count w

@[simp] theorem count_append (x y : List Bool) : count (x ++ y) = count x + count y := by
  induction x with
  | nil => simp [count]
  | cons b x ih => simp [count, ih, add_assoc]

def endpoint {n : ℕ} (x : Word n) := count x.val
def first {n : ℕ} (x : Word n) := count (x.val.take 1)

theorem first_join {m n : ℕ} (hm : 0 < m) (x : Word m × Word n) :
    first (join m n x) = first x.1 := by
  unfold first
  rw [join_val, List.take_append_of_le_length (by rw [x.1.property]; exact hm)]

theorem first_one {n : ℕ} (x : Word 1 × Word n) :
    first (join 1 n x) = endpoint x.1 := by
  rw [first_join (by decide)]
  unfold first endpoint
  rw [List.take_of_length_le (le_of_eq x.1.property)]

@[simp] theorem endpoint_join {m n : ℕ} (x : Word m × Word n) :
    endpoint (join m n x) = endpoint x.1 + endpoint x.2 := by
  simp [endpoint]

theorem singleton_word (x : Word 1) : ∃ b, x.val = [b] := by
  exact List.length_eq_one_iff.mp x.property

theorem endpoint_inj : Function.Injective (@endpoint 1) := by
  intro x y h
  obtain ⟨b,hb⟩ := singleton_word x
  obtain ⟨c,hc⟩ := singleton_word y
  apply Subtype.ext
  rw [hb, hc]
  cases b <;> cases c <;> simp_all [endpoint, count, up]

def jump (u v : ℝ) : ℝ := u^2 + u*v + v^2

/-- Cost for equal-length lists, starting at an integer offset.
Equal-length words reach the last clause together at the empty pair. -/
def energy (z : ℤ) : List Bool → List Bool → ℝ
  | b :: x, c :: y =>
    let t := z + up b - up c
    jump (z : ℝ) (t : ℝ) + energy t x y
  | _, _ => 0

theorem energy_self (x : List Bool) : energy 0 x x = 0 := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [energy, jump, ih]

theorem energy_append (z : ℤ) (x y u v : List Bool) (h : x.length = y.length) :
    energy z (x ++ u) (y ++ v) =
      energy z x y + energy (z + count x - count y) u v := by
  induction x generalizing z y with
  | nil =>
    have hy := List.eq_nil_of_length_eq_zero h.symm
    simp [hy, energy, count]
  | cons b x ih =>
    cases y with
    | nil => simp at h
    | cons c y =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.cons_append, energy, count, ih _ _ h, add_assoc]
      have he : z + up b - up c + count x - count y =
          z + (up b + count x) - (up c + count y) := by ring
      rw [he]

@[simp] theorem energy_one (z : ℤ) (x y : Word 1) :
    energy z x.val y.val = jump (z : ℝ) ((z + endpoint x - endpoint y : ℤ) : ℝ) := by
  obtain ⟨b,hb⟩ := singleton_word x
  obtain ⟨c,hc⟩ := singleton_word y
  simp [hb, hc, endpoint, count, energy]

/-- Normalized coherent-state Gram matrix. Use a = 2 h^3 / 3 at step size h. -/
def gram (a : ℝ) (n : ℕ) : Matrix (Word n) (Word n) ℝ :=
  Matrix.of fun x y => (1/2 : ℝ)^n * Real.exp (-a * energy 0 x.val y.val)

@[simp] theorem gram_apply (a : ℝ) (n : ℕ) (x y : Word n) :
    gram a n x y = (1/2 : ℝ)^n * Real.exp (-a * energy 0 x.val y.val) := rfl

@[simp] theorem gram_trace (a : ℝ) (n : ℕ) : (gram a n).trace = 1 := by
  simp [trace, diag_apply, energy_self]

theorem gram_zero (a : ℝ) : gram a 0 = 1 := by
  ext x y
  have hx := List.eq_nil_of_length_eq_zero x.property
  have hy := List.eq_nil_of_length_eq_zero y.property
  have h : x = y := Subtype.ext (hx.trans hy.symm)
  subst y
  rw [Matrix.one_apply_eq, gram_apply, energy_self]
  simp

theorem gram_join (a : ℝ) {m n : ℕ} (x y : Word m × Word n) :
    gram a (m+n) (join m n x) (join m n y) =
      gram a m x.1 y.1 * ((1/2 : ℝ)^n *
        Real.exp (-a * energy (endpoint x.1 - endpoint y.1) x.2.val y.2.val)) := by
  simp only [gram_apply, join_val, energy_append _ _ _ _ _ (x.1.property.trans y.1.property.symm),
    endpoint, zero_add, pow_add, mul_add, Real.exp_add]
  ring

end Wave
