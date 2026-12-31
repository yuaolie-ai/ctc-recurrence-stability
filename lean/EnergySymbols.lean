import ProjectionSetsFunctions
import LatEvolution
import NormalModel

open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Spectral
variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open Detector.Generator Detector.Stone
variable {K : H → H → Prop} {G : ℝ → H ≃ₗᵢ[ℂ] H}

theorem proj_norm {M : Model X H} (s : Set X) (hs : MeasurableSet s)
    {A : H →L[ℂ] H} (h : Rep M (s.indicator (fun _ => (1:ℂ))) A) (x : H) :
    ‖A x‖^2 = (M.μ x).real s := by
  have eq : (fun z => ‖s.indicator (fun _ => (1:ℂ)) z‖^2) =
      s.indicator (fun _ => (1:ℝ)) := by
    funext z
    by_cases hz : z ∈ s <;> simp [hz]
  rw [h.integral_sq,eq,integral_indicator hs,setIntegral_const]
  simp

theorem null_pole {M : Model X H} {r : X → ℂ} {A : H →L[ℂ] H}
    (h : Rep M r A) (hi : Function.Injective A) (x : H) :
    ∀ᵐ z ∂M.μ x, r z ≠ 0 := by
  let s := {z | r z = 0}
  have hs : MeasurableSet s := measurableSet_eq_fun h.meas measurable_const
  obtain ⟨B,hB⟩ := indicator_rep M s hs
  have he : A * B = 0 := by
    apply (h.mul hB).ae_eq (Rep.zero M)
    intro v
    apply Eventually.of_forall
    intro z
    by_cases hz : r z = 0 <;> simp [s,hz]
  have hb : B x = 0 := hi (by
    rw [map_zero,← ContinuousLinearMap.mul_apply,he,ContinuousLinearMap.zero_apply])
  have h0 := (proj_norm s hs hB x).symm
  rw [hb,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h0
  simpa only [ae_iff,not_not] using (measureReal_eq_zero_iff (measure_ne_top (M.μ x) s)).mp h0

theorem energy_measurable : Measurable energy := by
  unfold energy
  fun_prop

def truncE (n : ℕ) (v : ℝ) : ℂ := if |v| ≤ (n:ℝ) then (v:ℂ) else 0

theorem truncE_meas (n : ℕ) : Measurable (truncE n) := by
  exact Measurable.ite (measurableSet_le (continuous_id.abs.measurable : Measurable (fun a : ℝ => |a|)) measurable_const)
    Complex.continuous_ofReal.measurable measurable_const

theorem truncE_bound (n : ℕ) (v : ℝ) : ‖truncE n v‖ ≤ (n:ℝ) := by
  unfold truncE
  split
  · simpa [Real.norm_eq_abs] using ‹|v| ≤ (n:ℝ)›
  · simp

theorem wave_meas (t : ℝ) : Measurable (wave t) := by
  unfold wave
  fun_prop

#print axioms proj_norm
#print axioms null_pole
#print axioms energy_measurable
#print axioms truncE
#print axioms truncE_meas
#print axioms truncE_bound
#print axioms wave_meas
end Detector.Spectral
