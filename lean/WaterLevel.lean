import CostAttainFock

/-! The scalar secular equation for a fixed active set. The residual
weight b includes both inactive atoms and any continuous part. -/
noncomputable section
namespace Detector.Marginal
set_option maxHeartbeats 1000000

def waterRoot (k A b p : ℝ) : ℝ :=
  let B := A^2 + k*b - p
  (B + Real.sqrt (B^2 + 4*k*p*b))/(2*k)

theorem water_root {k A b p l : ℝ} (hk : 0 < k) (hb : 0 ≤ b) (hp : 0 < p)
    (hl : 0 < l) :
    A^2/(k*l+p) + b/l = 1 ↔ l = waterRoot k A b p := by
  let B := A^2 + k*b - p
  have hc : 0 < k*l+p := by positivity
  have he : A^2/(k*l+p) + b/l = 1 ↔ k*l^2 - B*l - p*b = 0 := by
    field_simp
    dsimp only [B]
    constructor <;> intro h <;> linarith only [h]
  rw [he]
  change _ ↔ l = (B + Real.sqrt (B^2 + 4*k*p*b))/(2*k)
  rw [eq_div_iff (by positivity : 2*k ≠ 0)]
  constructor
  · intro h
    have hn : 0 ≤ 2*k*l - B := by
      apply nonneg_of_mul_nonneg_left _ hl
      nlinarith only [h, mul_nonneg hk.le (sq_nonneg l), mul_nonneg hp.le hb]
    have hd : B^2 + 4*k*p*b = (2*k*l-B)^2 := by
      linarith only [congrArg (fun u : ℝ => 4*k*u) h]
    rw [hd,Real.sqrt_sq hn]
    ring
  · intro h
    have hd := Real.sq_sqrt (by positivity : 0 ≤ B^2 + 4*k*p*b)
    rw [show Real.sqrt (B^2 + 4*k*p*b) = l*(2*k)-B by linarith only [h]] at hd
    apply (mul_eq_zero.mp (show k * (k*l^2-B*l-p*b) = 0 by linarith only [hd])).resolve_left hk.ne'

#print axioms water_root
end Detector.Marginal
