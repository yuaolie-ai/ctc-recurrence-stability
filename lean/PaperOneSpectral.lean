import LatticeStability
import LatFirstMoment
import SpinAnalyticEndpoint
import LatResidual
import LatRotation
import LatTolerance
import LatSmoothExample

/-! Direct neighborhood proof of the manuscript's lattice equivalence.
The forward direction uses the nonzero projection of every neighborhood
of a spectral point. The reverse direction uses the vector measures. -/

open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open Detector.Generator Detector.Stone
variable {K : H → H → Prop} {G : ℝ → H ≃ₗᵢ[ℂ] H}

variable {P : PVM H} {ν : H → Measure ℝ} {L : ℕ → H →L[ℂ] H}

theorem Resolves.project_zero (a : Resolves K G P ν L) (s : Set ℝ) (hs : MeasurableSet s)
    (hn : ∀ x, ∀ᵐ v ∂ν x, v ∉ s) : P.proj s = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  have hz : ν x s = 0 := by simpa only [ae_iff,not_not,Set.setOf_mem_eq] using hn x
  have h := a.weight s hs x
  rw [Measure.real,hz,ENNReal.toReal_zero] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm)

theorem Resolves.projection_grid (a : Resolves K G P ν L) (hG : Autonomous K G)
    {T : ℝ} (ht : 0 < T) (θ : ℝ) :
    (∀ x, G T x = wave 1 θ • x) ↔ spec K ⊆ grid T θ := by
  constructor
  · intro h z hz
    obtain ⟨hk,hu⟩ := generator_data hG
    have hr := spec_real hk hu hz
    rw [hr] at hz ⊢
    apply (wave_iff ht θ _).mp
    by_contra hne
    have hc : Continuous (wave T) := by unfold wave; fun_prop
    have ho : IsOpen {v | wave T v ≠ wave 1 θ} := (isClosed_eq hc continuous_const).isOpen_compl
    obtain ⟨δ,hd,hb⟩ := Metric.isOpen_iff.mp ho z.re hne
    apply (a.support z.re).mp hz δ hd
    apply a.project_zero _ Metric.isOpen_ball.measurableSet
    intro x
    filter_upwards [(a.vector_grid hG ht θ x).mp (h x)] with v hv
    exact fun hmem => hb hmem ((wave_iff ht θ v).mpr hv)
  · intro hs x
    exact (a.vector_grid hG ht θ x).mpr ((a.spec_ae x).mono fun _ hz => hs hz)

/-- The paper's real-energy criterion, with no supplied PVM. -/
theorem paper_lattice (hG : Autonomous K G) {T : ℝ} (ht : 0 < T) (θ : ℝ) :
    (∀ x, G T x = Complex.exp (-((θ:ℂ)) * Complex.I) • x) ↔
    spec K ⊆ {z | ∃ n : ℤ, z = (((θ + 2 * Real.pi * n) / T : ℝ) : ℂ)} := by
  obtain ⟨P,ν,L,a⟩ := spectral_existence hG
  simpa only [wave,one_mul,grid] using a.projection_grid hG ht θ

#print axioms Resolves.project_zero
#print axioms Resolves.projection_grid
#print axioms paper_lattice
end Detector.Spectral
