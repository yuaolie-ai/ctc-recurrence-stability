import Expectation
import ProjectionSetsFunctions

/-! The pushforward of the vector measures by the real energy function
determines bounded Borel integrals uniquely. Complex polarization applies
to all bounded operators, without a self-adjointness restriction. -/
open MeasureTheory
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Spectral
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem diagonal_ext {A B : H →L[ℂ] H} (h : ∀ x, ⟪x,A x⟫ = ⟪x,B x⟫) : A = B := by
  have he : A.toLinearMap = B.toLinearMap := by
    apply (ext_inner_map _ _).mp
    intro x
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) (h x)
  exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun he x

variable [CompleteSpace H]

theorem borel_integral (M : Model X H) {e : X → ℝ} (hme : Measurable e)
    {f : ℝ → ℂ} (hf : Measurable f) (hb : ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C) :
    ∃! A : H →L[ℂ] H, ∀ x : H, ⟪x,A x⟫ = ∫ v, f v ∂(M.μ x).map e := by
  obtain ⟨C,hC⟩ := hb
  obtain ⟨A,hA,_⟩ := bounded_borel_rep M (hf.comp hme) C (fun z => hC (e z))
  have he (x : H) : ⟪x,A x⟫ = ∫ v, f v ∂(M.μ x).map e := by
    rw [integral_map hme.aemeasurable hf.aestronglyMeasurable]
    exact hA.expectation x
  exact ⟨A,he,fun _ h => diagonal_ext (fun x => (h x).trans (he x).symm)⟩

theorem integral_proj (M : Model X H) {e : X → ℝ} (hme : Measurable e)
    (s : Set ℝ) (hs : MeasurableSet s) {A : H →L[ℂ] H}
    (hA : Rep M ((e ⁻¹' s).indicator (fun _ => (1:ℂ))) A) (x : H) :
    ⟪x,A x⟫ = ∫ v, s.indicator (fun _ => (1:ℂ)) v ∂(M.μ x).map e := by
  have hf : Measurable (s.indicator (fun _ => (1:ℂ))) := measurable_const.indicator hs
  rw [integral_map hme.aemeasurable hf.aestronglyMeasurable,hA.expectation]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    by_cases hz : e z ∈ s <;> simp [Set.indicator,hz]

#print axioms diagonal_ext
#print axioms borel_integral
#print axioms integral_proj
end Detector.Spectral
