module

public import Wave.Curvature

@[expose] public section

noncomputable section
open Matrix
open scoped Kronecker MatrixOrder

namespace Wave

/-! A squeeze lemma for convex and concave sequences separated by a bounded gap. -/

open Filter Topology

structure Sandwich (f g : ℕ → ℝ) (c : ℝ) : Prop where
  f0 : f 0 = 0
  g0 : g 0 = 0
  lo : Monotone (inc f)
  hi : Antitone (inc g)
  order : ∀ n, inc f n ≤ inc g n
  bound : ∀ n, g n ≤ f n + c

def rate (f : ℕ → ℝ) := ⨆ n, inc f n
def loss (f : ℕ → ℝ) := ⨆ n : ℕ, (n:ℝ) * rate f - f n
def surplus (f g : ℕ → ℝ) := ⨆ n : ℕ, g n - (n:ℝ) * rate f

namespace Sandwich
variable {f g : ℕ → ℝ} {c : ℝ} (h : Sandwich f g c)

include h

theorem cross (n m : ℕ) : inc f n ≤ inc g m :=
  (h.lo (le_max_left n m)).trans ((h.order _).trans (h.hi (le_max_right n m)))

theorem bounded : BddAbove (Set.range (inc f)) :=
  ⟨inc g 0, by rintro _ ⟨n, rfl⟩; exact h.cross n 0⟩

theorem bracket (n : ℕ) : inc f n ≤ rate f ∧ rate f ≤ inc g n :=
  ⟨le_ciSup h.bounded _, ciSup_le (fun k => h.cross k n)⟩

theorem loss_mono : Monotone (fun n : ℕ => (n:ℝ) * rate f - f n) := by
  apply monotone_nat_of_le_succ
  intro n
  have hr := (h.bracket n).1
  unfold inc at hr
  push_cast
  linarith

theorem surplus_mono : Monotone (fun n : ℕ => g n - (n:ℝ) * rate f) := by
  apply monotone_nat_of_le_succ
  intro n
  have hr := (h.bracket n).2
  unfold inc at hr
  push_cast
  linarith

theorem finite_errors (n : ℕ) :
    0 ≤ (n:ℝ) * rate f - f n ∧ 0 ≤ g n - (n:ℝ) * rate f ∧
    (n:ℝ) * rate f - f n ≤ c ∧ g n - (n:ℝ) * rate f ≤ c := by
  have hu := h.loss_mono (Nat.zero_le n)
  have hv := h.surplus_mono (Nat.zero_le n)
  simp only [h.f0, h.g0, Nat.cast_zero, zero_mul, sub_zero] at hu hv
  exact ⟨hu, hv, by linarith [h.bound n], by linarith [h.bound n]⟩

theorem loss_bdd : BddAbove (Set.range (fun n : ℕ => (n:ℝ) * rate f - f n)) :=
  ⟨c, by rintro _ ⟨n, rfl⟩; exact (h.finite_errors n).2.2.1⟩

theorem surplus_bdd : BddAbove (Set.range (fun n : ℕ => g n - (n:ℝ) * rate f)) :=
  ⟨c, by rintro _ ⟨n, rfl⟩; exact (h.finite_errors n).2.2.2⟩

theorem loss_limit :
    Tendsto (fun n : ℕ => (n:ℝ) * rate f - f n) atTop (𝓝 (loss f)) :=
  tendsto_atTop_ciSup h.loss_mono h.loss_bdd

theorem surplus_limit :
    Tendsto (fun n : ℕ => g n - (n:ℝ) * rate f) atTop (𝓝 (surplus f g)) :=
  tendsto_atTop_ciSup h.surplus_mono h.surplus_bdd

theorem constants : 0 ≤ loss f ∧ 0 ≤ surplus f g ∧ loss f + surplus f g ≤ c := by
  refine ⟨(h.finite_errors 0).1.trans (le_ciSup h.loss_bdd 0),
    (h.finite_errors 0).2.1.trans (le_ciSup h.surplus_bdd 0), ?_⟩
  apply le_of_tendsto (h.loss_limit.add h.surplus_limit)
  exact Eventually.of_forall fun n => by linarith [h.bound n]

theorem residual (n : ℕ) :
    0 ≤ f n - ((n:ℝ) * rate f - loss f) ∧
    0 ≤ ((n:ℝ) * rate f + surplus f g) - g n := by
  have hl : (n:ℝ) * rate f - f n ≤ loss f := le_ciSup h.loss_bdd n
  have hu : g n - (n:ℝ) * rate f ≤ surplus f g := le_ciSup h.surplus_bdd n
  constructor <;> linarith

theorem affine :
    Tendsto (fun n : ℕ => f n - ((n:ℝ) * rate f - loss f)) atTop (𝓝 0) := by
  have ht := (tendsto_const_nhds (x := loss f)).sub h.loss_limit
  rw [sub_self] at ht
  exact ht.congr' (Eventually.of_forall fun n => by ring)

theorem upper_affine :
    Tendsto (fun n : ℕ => ((n:ℝ) * rate f + surplus f g) - g n) atTop (𝓝 0) := by
  have ht := (tendsto_const_nhds (x := surplus f g)).sub h.surplus_limit
  rw [sub_self] at ht
  exact ht.congr' (Eventually.of_forall fun n => by ring)

theorem gap_limit : Tendsto (fun n => g n - f n) atTop (𝓝 (loss f + surplus f g)) :=
  (h.loss_limit.add h.surplus_limit).congr' (Eventually.of_forall fun n => by ring)

theorem lower_rate : Tendsto (inc f) atTop (𝓝 (rate f)) :=
  tendsto_atTop_ciSup h.lo h.bounded

theorem upper_rate : Tendsto (inc g) atTop (𝓝 (rate f)) := by
  have hgap := (h.gap_limit.comp (tendsto_add_atTop_nat 1)).sub h.gap_limit
  have ht := h.lower_rate.add hgap
  rw [sub_self, add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, inc]
  ring

theorem width_anti : Antitone (fun n => inc g n - inc f n) :=
  fun _ _ hnm => sub_le_sub (h.hi hnm) (h.lo hnm)

theorem block_width (n m : ℕ) :
    (m:ℝ) * (inc g (n+m) - inc f (n+m)) ≤ (g (n+m) - f (n+m)) - (g n - f n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hh := h.width_anti (Nat.le_succ (n+m))
    have hw := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) m)
    rw [Nat.add_succ n m, Nat.cast_succ]
    simp only [inc, Nat.succ_eq_add_one] at *
    linarith

theorem finite_width (n : ℕ) :
    ((n:ℝ)+1) * (inc g n - inc f n) ≤ g (n+1) - f (n+1) := by
  have hw := h.block_width 0 n
  rw [Nat.zero_add, h.f0, h.g0] at hw
  unfold inc at *
  linarith

theorem width_bound (n : ℕ) :
    inc g n - inc f n ≤ c / ((n:ℝ)+1) := by
  rw [le_div_iff₀ (by positivity)]
  linarith [h.finite_width n, h.bound (n+1)]

/-- The two finite increments close faster than the uniform inverse-length bound. -/
theorem width_vanish :
    Tendsto (fun n : ℕ => (n:ℝ) * (inc g n - inc f n)) atTop (𝓝 0) := by
  have hg := h.gap_limit
  have hh := hg.comp (Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0))
  have hu := (hg.sub hh).const_mul (2 : ℝ)
  rw [sub_self, mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
  · intro n
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (h.order n))
  intro n
  change (n:ℝ) * _ ≤ 2 * ((g n - f n) - (g (n/2) - f (n/2)))
  have he : n / 2 + (n - n / 2) = n := by omega
  have hb := h.block_width (n/2) (n - n/2)
  rw [he] at hb
  have hle : (n:ℝ) ≤ 2 * ((n - n/2 : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 2 * (n - n/2) by omega)
  exact (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr (h.order n))).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb (by norm_num))

end Sandwich

theorem waveform_sandwich {a : ℝ} (ha : 0 < a) :
    Sandwich (S a) (T a) (Real.log (theta (3*a/4))) :=
  ⟨S_zero a, T_zero a, inc_S_mono ha, inc_T_anti ha, inc_order ha, gap_bound ha⟩

end Wave
