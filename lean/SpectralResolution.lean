import ProjectionLaw
import LatBorelIntegral
import MomentDomain
import EnergyModel

/-! A real-line resolution for an unbounded generator.
Scalar measures, projections, bounded integrals, the graph limit and
the entire time evolution are required to agree. -/

open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open Detector.Generator Detector.Stone
variable {K : H → H → Prop} {G : ℝ → H ≃ₗᵢ[ℂ] H}

structure Resolves (K : H → H → Prop) (G : ℝ → H ≃ₗᵢ[ℂ] H)
    (P : PVM H) (ν : H → Measure ℝ) (L : ℕ → H →L[ℂ] H) : Prop where
  finite : ∀ x, IsFiniteMeasure (ν x)
  weight : ∀ s, MeasurableSet s → ∀ x, (ν x).real s = ‖P.proj s x‖^2
  spec_ae : ∀ x, ∀ᵐ (v : ℝ) ∂ν x, (v:ℂ) ∈ spec K
  support : ∀ t : ℝ, (t:ℂ) ∈ spec K ↔
    ∀ δ : ℝ, 0 < δ → P.proj (Metric.ball t δ) ≠ 0
  bounded : ∀ f : ℝ → ℂ, Measurable f → (∃ C : ℝ, ∀ v, ‖f v‖ ≤ C) →
    ∃! A : H →L[ℂ] H, ∀ x, ⟪x,A x⟫ = ∫ v, f v ∂ν x
  indicator : ∀ s : Set ℝ, MeasurableSet s → ∀ x,
    ⟪x,P.proj s x⟫ = ∫ v, s.indicator (fun _ => (1:ℂ)) v ∂ν x
  evolution : ∀ t x, ⟪x,G t x⟫ = ∫ v, wave t v ∂ν x
  cutoff : ∀ n x, ⟪x,L n x⟫ = ∫ v, truncE n v ∂ν x
  graph : ∀ x y, K x y ↔ Tendsto (fun n => L n x) atTop (𝓝 y)
  domain : ∀ x, (∃ y, K x y) ↔ Integrable (fun v => v^2) (ν x)
  moment : ∀ x y, K x y → ‖y‖^2 = ∫ v, v^2 ∂ν x

theorem Resolves.total {P : PVM H} {ν : H → Measure ℝ} {L : ℕ → H →L[ℂ] H}
    (r : Resolves K G P ν L) (x : H) : (ν x).real Set.univ = ‖x‖^2 := by
  rw [r.weight Set.univ MeasurableSet.univ,P.univ,ContinuousLinearMap.one_apply]

theorem Resolves.orthogonal {P : PVM H} {ν : H → Measure ℝ} {L : ℕ → H →L[ℂ] H}
    (_r : Resolves K G P ν L) {s t : Set ℝ} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hd : Disjoint s t) : P.proj s * P.proj t = 0 := by
  rw [← P.inter _ _ hs ht,Set.disjoint_iff_inter_eq_empty.mp hd,P.empty]

#print axioms Resolves.total
#print axioms Resolves.orthogonal
end Detector.Spectral
