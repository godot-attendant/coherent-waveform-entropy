module

public import Wave.CoinFloor

@[expose] public section

noncomputable section
open Matrix
open scoped Kronecker MatrixOrder

namespace Wave

variable {a : ℝ}

namespace Lattice

/-- Convert the mass removed in the Fourier proof to its closed form. -/
theorem mass_eq (ha : 0 < a) :
    mass a = Real.sqrt (Real.pi / a) * Real.exp (-(Real.pi^2) / (4*a)) := by
  have hs : Real.sqrt (Real.pi / a) * Real.sqrt (Real.pi / (1/(4*a))) =
      2 * Real.pi := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ Real.pi / a),
      show Real.pi / a * (Real.pi / (1/(4*a))) = (2 * Real.pi)^2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  rw [mass, div_eq_iff (by positivity), ← hs,
    show -(1/(4*a))*Real.pi^2 = -(Real.pi^2) / (4*a) by ring]
  ring

/-- On two adjacent labels, test the lower bound on their difference. -/
theorem mass_lt_one (ha : 0 < a) : mass a < 1 := by
  let f : Bool → ℤ := fun i => if i then 1 else 0
  let x : Bool → ℝ := fun i => if i then -1 else 1
  have h := (lower ha f).dotProduct_mulVec_nonneg x
  norm_num [x, f, dotProduct, Matrix.mulVec, Fintype.sum_bool, Matrix.smul_apply] at h
  have hu : mass a ≤ 1 - Real.exp (-a) := by linarith
  exact hu.trans_lt (sub_lt_self _ (Real.exp_pos _))

end Lattice

namespace Continuation

theorem fullFraction_pos (ha : 0 < a) : 0 < fullFraction a := by
  have hc : coinMass a < 1 := sub_lt_self 1 (Real.exp_pos _)
  exact add_pos (fraction_pos ha) (mul_pos (sub_pos.mpr hc)
    (Lattice.mass_pos (show 0 < 3*a/4 by positivity)))

theorem fullFraction_lt (ha : 0 < a) : fullFraction a < 1 := by
  have hc : coinMass a < 1 := sub_lt_self 1 (Real.exp_pos _)
  have h₁ := mul_lt_of_lt_one_right (coinMass_pos ha)
    (Lattice.mass_lt_one (show 0 < 3*a by positivity))
  have h₂ := mul_lt_of_lt_one_right (sub_pos.mpr hc)
    (Lattice.mass_lt_one (show 0 < 3*a/4 by positivity))
  unfold fullFraction fraction
  linarith

end Continuation
end Wave
