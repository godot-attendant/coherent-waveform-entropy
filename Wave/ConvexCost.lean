module

public import Wave.Curvature

@[expose] public section

noncomputable section
open Matrix
open scoped Kronecker MatrixOrder

namespace Wave

/-! Convexity of the entropy cost of pinching. It follows by applying the
data processing inequality to the two divergences from the mixture. -/

variable {I L : Type} [Fintype I] [DecidableEq I] [DecidableEq L]
variable {A B : Matrix I I ℝ}

lemma pinch_rel_le (f : I → L) (ha : A.PosDef) (hb : B.PosDef) :
    rel (pinch f A) (pinch f B) ≤ rel A B := by
  rw [← blocks_channel, ← blocks_channel f B]
  apply data_processing _ (blocks_tp f) ha hb
  · rw [blocks_channel]; exact pinch_pd _ ha
  · rw [blocks_channel]; exact pinch_pd _ hb

lemma entropy_mix_identity (p : ℝ) (A B : Matrix I I ℝ) :
    let M := p • A + (1-p) • B
    p * rel A M + (1-p) * rel B M =
      entropy M - p * entropy A - (1-p) * entropy B := by
  let M := p • A + (1-p) • B
  have he : (M * mlog M).trace =
      p * (A * mlog M).trace + (1-p) * (B * mlog M).trace := by
    change ((p • A + (1-p) • B) * mlog M).trace = _
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, trace_add, trace_smul, trace_smul]
    rfl
  change p * rel A M + (1-p) * rel B M =
      entropy M - p * entropy A - (1-p) * entropy B
  rw [entropy, entropy, entropy, he]
  unfold rel
  ring

theorem cost_convex (f : I → L) (ha : A.PosDef) (hb : B.PosDef)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    cost f (p • A + (1-p) • B) ≤ p * cost f A + (1-p) * cost f B := by
  let M := p • A + (1-p) • B
  have hM : M.PosDef := (ha.smul hp).add (hb.smul (sub_pos.mpr hp'))
  have hP : pinch f M = p • pinch f A + (1-p) • pinch f B := by
    ext i j
    by_cases h : f i = f j <;> simp [h, M]
  have h := add_le_add
    (mul_le_mul_of_nonneg_left (pinch_rel_le f ha hM) hp.le)
    (mul_le_mul_of_nonneg_left (pinch_rel_le f hb hM) (sub_nonneg.mpr hp'.le))
  change cost f M ≤ _
  unfold cost
  rw [hP] at h ⊢
  dsimp only [M] at h ⊢
  rw [entropy_mix_identity, entropy_mix_identity] at h
  linarith

end Wave
