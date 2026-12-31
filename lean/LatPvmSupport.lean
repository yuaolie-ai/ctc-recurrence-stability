import ProjectionLaw
import EnergySymbols
import LatSupport

/-! The topological support of the real projection-valued measure is
exactly the graph spectrum. The condition uses neighborhoods and thus
does not require an atom at the tested energy. -/
open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Spectral
variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open Detector.Generator Detector.Stone
variable {M : Model X H} {r : X → ℂ} {e : X → ℝ} {K : H → H → Prop}

theorem pvm_support (hk : AdjGraph K) (hu : ∀ y, K 0 y → y = 0)
    (P : Reg K 1) (hR : Rep M r P.R)
    (he : ∀ x, ∀ᵐ z ∂M.μ x, (1+Complex.I*(e z:ℂ))*r z=1)
    (hspec : ∀ x, ∀ᵐ z ∂M.μ x, (e z:ℂ) ∈ spec K)
    (hme : Measurable e) (Q : PVM H)
    (hQ : ∀ s : Set ℝ, MeasurableSet s →
      Rep M ((e ⁻¹' s).indicator (fun _ => (1:ℂ))) (Q.proj s)) (t : ℝ) :
    (t:ℂ) ∈ spec K ↔ ∀ δ : ℝ, 0 < δ → Q.proj (Metric.ball t δ) ≠ 0 := by
  constructor
  · intro ht δ hd hz
    obtain ⟨x,hx⟩ := support_ball hk hu P hR he ht hd
    have hs : MeasurableSet (Metric.ball t δ) := Metric.isOpen_ball.measurableSet
    have h0 := (proj_norm _ (hme hs) (hQ _ hs) x).symm
    rw [hz,ContinuousLinearMap.zero_apply,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h0
    have hh := (measureReal_eq_zero_iff (measure_ne_top (M.μ x) _)).mp h0
    change M.μ x {z | dist (e z) t < δ} = 0 at hh
    apply hx
    rw [ae_iff]
    simpa only [not_le] using hh
  · intro hp
    by_contra ht
    have ho := (real_spec_closed hk hu).isOpen_compl
    obtain ⟨δ,hd,hb⟩ := Metric.isOpen_iff.mp ho t ht
    apply hp δ hd
    apply (hQ _ Metric.isOpen_ball.measurableSet).ae_eq (Rep.zero M)
    intro x
    filter_upwards [hspec x] with z hz
    have hn : e z ∉ Metric.ball t δ := fun h => hb h hz
    simp [Set.indicator,hn]

#print axioms pvm_support
end Detector.Spectral
