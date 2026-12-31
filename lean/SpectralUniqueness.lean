import SpectralResolution
import LatMeasureUnique

/-! The same group determines all finite vector measures and hence
the bounded integrals. Only Borel evaluations of a PVM are compared. -/

open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open Detector.Generator Detector.Stone
variable {K : H → H → Prop} {G : ℝ → H ≃ₗᵢ[ℂ] H}

variable {P Q : PVM H} {μ ν : H → Measure ℝ} {L N : ℕ → H →L[ℂ] H}

theorem Resolves.measure_unique (a : Resolves K G P μ L) (b : Resolves K G Q ν N) :
    μ = ν := by
  funext x
  haveI := a.finite x
  haveI := b.finite x
  apply wave_measure_unique
  intro t
  rw [← a.evolution,← b.evolution]

theorem Resolves.unique (a : Resolves K G P μ L) (b : Resolves K G Q ν N) :
    μ = ν ∧ (∀ s, MeasurableSet s → P.proj s = Q.proj s) ∧ L = N := by
  have he := a.measure_unique b
  refine ⟨he,?_,?_⟩
  · intro s hs
    apply diagonal_ext
    intro x
    rw [a.indicator s hs,b.indicator s hs,he]
  · funext n
    apply diagonal_ext
    intro x
    rw [a.cutoff,b.cutoff,he]

/-- Independence of the choice of resolution and group for a fixed graph. -/
theorem spectral_unique {V : ℝ → H ≃ₗᵢ[ℂ] H}
    (hg : Autonomous K G) (a : Resolves K G P μ L)
    (hv : Autonomous K V) (b : Resolves K V Q ν N) :
    G = V ∧ μ = ν ∧ (∀ s, MeasurableSet s → P.proj s = Q.proj s) ∧ L = N := by
  have he := Detector.General.Affine.unique_group hg hv
  subst V
  exact ⟨rfl,a.unique b⟩

#print axioms Resolves.measure_unique
#print axioms Resolves.unique
#print axioms spectral_unique
end Detector.Spectral
