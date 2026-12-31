import SpectralResolution

/-! The expectation of the unbounded generator is the first spectral
moment on its domain. Finiteness and the second moment guarantee
absolute integrability, with no bounded-energy hypothesis. -/
open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : H → H → Prop} {G : ℝ → H ≃ₗᵢ[ℂ] H} {P : PVM H}
  {ν : H → Measure ℝ} {L : ℕ → H →L[ℂ] H}

theorem Resolves.first_integrable (h : Resolves K G P ν L) {x y : H} (hxy : K x y) :
    Integrable (fun v : ℝ => v) (ν x) := by
  letI : IsFiniteMeasure (ν x) := h.finite x
  have hi := (h.domain x).mp ⟨y,hxy⟩
  refine ((integrable_const (1:ℝ)).add hi).mono' measurable_id.aestronglyMeasurable ?_
  refine Eventually.of_forall fun v => ?_
  change ‖v‖ ≤ 1 + v^2
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (|v| - 1/2),sq_abs v]

theorem Resolves.first_integrable_complex (h : Resolves K G P ν L) {x y : H} (hxy : K x y) :
    Integrable (fun v : ℝ => (v:ℂ)) (ν x) := by
  refine (h.first_integrable hxy).norm.mono'
    Complex.continuous_ofReal.measurable.aestronglyMeasurable ?_
  exact Eventually.of_forall fun v => (Complex.norm_real v).le

theorem Resolves.first_moment (h : Resolves K G P ν L) {x y : H} (hxy : K x y) :
    ⟪x,y⟫ = ∫ v : ℝ, (v:ℂ) ∂ν x := by
  have ht : Tendsto (fun n => ⟪x,L n x⟫) atTop (𝓝 ⟪x,y⟫) :=
    tendsto_const_nhds.inner ((h.graph x y).mp hxy)
  have hd := tendsto_integral_filter_of_dominated_convergence (μ := ν x)
    (F := truncE) (f := fun v : ℝ => (v:ℂ)) (l := atTop) (fun v : ℝ => ‖v‖)
    (Eventually.of_forall fun n => (truncE_meas n).aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun v => by
      unfold truncE
      split
      · exact (Complex.norm_real v).le
      · rw [norm_zero]
        exact norm_nonneg _)
    (h.first_integrable hxy).norm (Eventually.of_forall fun v => momentCut_limit id v)
  exact tendsto_nhds_unique (ht.congr fun n => h.cutoff n x) hd

#print axioms Resolves.first_integrable
#print axioms Resolves.first_integrable_complex
#print axioms Resolves.first_moment
end Detector.Spectral

