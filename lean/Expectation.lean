import MeasureLimits

/-! Polarization of the scalar squared-norm identity recovers the
complex diagonal matrix elements for every represented function. -/
open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Spectral.Rep
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : Model X H} {f : X → ℂ} {A : H →L[ℂ] H}

theorem integrable_vector (h : Rep M f A) (x : H) : Integrable f (M.μ x) := by
  obtain ⟨C,_,hb⟩ := h.bound
  exact (integrable_const C).mono' h.meas.aestronglyMeasurable (Eventually.of_forall hb)

theorem square_integrable (h : Rep M f A) (x : H) :
    Integrable (fun z => ‖f z‖^2) (M.μ x) := by
  obtain ⟨C,_,hb⟩ := h.bound
  apply (integrable_const (C^2)).mono' (h.meas.norm.pow_const 2).aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb z) 2

theorem expectation_re (h : Rep M f A) (x : H) :
    RCLike.re ⟪x,A x⟫ = RCLike.re (∫ z, f z ∂M.μ x) := by
  have h₁ := (one M).add h
  have h₂ := (one M).sub h
  have hz (z : X) : ‖(1:ℂ) + f z‖^2 - ‖(1:ℂ) - f z‖^2 = 4 * RCLike.re (f z) := by
    rw [norm_add_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ),RCLike.inner_apply,map_one,mul_one]
    ring
  have he := congrArg₂ (fun a b : ℝ => a-b) (h₁.integral_sq x) (h₂.integral_sq x)
  dsimp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply] at he
  rw [← integral_sub (h₁.square_integrable x) (h₂.square_integrable x),
      norm_add_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ)] at he
  simp_rw [hz] at he
  rw [integral_const_mul,integral_re (h.integrable_vector x)] at he
  linarith only [he]

theorem expectation (h : Rep M f A) (x : H) :
    ⟪x,A x⟫ = ∫ z, f z ∂M.μ x := by
  apply Complex.ext
  · exact h.expectation_re x
  have hh := (h.scale Complex.I).expectation_re x
  rw [ContinuousLinearMap.smul_apply,inner_smul_right,integral_const_mul] at hh
  change (Complex.I * ⟪x,A x⟫).re = (Complex.I * (∫ z, f z ∂M.μ x)).re at hh
  simpa only [Complex.I_mul_re,neg_inj] using hh

#print axioms integrable_vector
#print axioms square_integrable
#print axioms expectation_re
#print axioms expectation
end Detector.Spectral.Rep
