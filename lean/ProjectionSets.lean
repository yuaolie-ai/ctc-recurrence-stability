import MeasureLimits
import ProjectionSetsBorel

/-! Every Borel indicator is represented in the model. -/
open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Spectral
variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem indicator_rep (M : Model X H) (s : Set X) (hs : MeasurableSet s) :
    ∃ A, Rep M (s.indicator (fun _ => (1:ℂ))) A := by
  refine borel_indicator (fun f => ∃ A, Rep M f A) (fun g => ⟨_,Rep.cont g⟩)
    ?_ ?_ ?_ s hs
  · rintro _ _ ⟨A,hA⟩ ⟨B,hB⟩
    exact ⟨_,hA.sub hB⟩
  · rintro _ _ ⟨A,hA⟩ ⟨B,hB⟩
    exact ⟨_,hA.mul hB⟩
  · intro g f h hb hf
    exact Rep.closed M h 1 hb hf

#print axioms indicator_rep
end Detector.Spectral
