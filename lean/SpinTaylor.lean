import SpinPaths

/-! Equal tangents and a uniform quartic estimate for the relative phase. -/
noncomputable section
namespace Detector.Clifford
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem tangent (A B : H →L[ℂ] H) :
    HasDerivAt (fun t : ℝ => mixOp A B 1 t) B 0 ∧
    HasDerivAt (fun t : ℝ => mixOp A B (Real.cos t) (Real.sin t)) B 0 := by
  have he (a b : ℝ) : mixOp A B a b = a • A + b • B := by
    simp only [mixOp,Complex.coe_smul]
  simp_rw [he]
  constructor
  · simpa using (((hasDerivAt_id' (0:ℝ)).smul_const B).const_add ((1:ℝ) • A))
  · simpa using (((Real.hasDerivAt_cos 0).smul_const A).add ((Real.hasDerivAt_sin 0).smul_const B))

theorem quartic (u : ℝ) :
    let Δ := 2*Real.pi*(Real.sqrt (1+u^2)-1)
    0 ≤ Real.pi*u^2 - Δ ∧ Real.pi*u^2 - Δ ≤ Real.pi*u^4 / 4 := by
  let r := Real.sqrt (1+u^2)
  have hr : r^2 = 1+u^2 := Real.sq_sqrt (by positivity)
  have hp : 1 ≤ r := by
    have h : 0 ≤ r := Real.sqrt_nonneg _
    nlinarith [sq_nonneg u]
  have he : Real.pi*u^2 - 2*Real.pi*(r-1) = Real.pi*(r-1)^2 := by
    linear_combination -Real.pi*hr
  dsimp only
  rw [he]
  have hb : r-1 ≤ u^2/2 := by nlinarith [sq_nonneg (r-1)]
  have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hp) hb 2
  refine ⟨by positivity,?_⟩
  exact (mul_le_mul_of_nonneg_left hsq Real.pi_pos.le).trans_eq (by ring)

#print axioms tangent
#print axioms quartic
end Detector.Clifford
