import PeriodFlow
import PeriodLevels
import OrbitRotation
/-! All events and exact stabilizers on the flat example, in coordinates
(t,z,r). The transverse coordinate is complex, with its real inner product. -/
open Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Periods
open Detector.Orbit Detector.Orbit.Seam Detector.Generator

open Detector.Orbit.Rotation Detector.Orbit.Cylinder Detector.Spectral Real
local instance piPos : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩

namespace Helix

theorem exponential (t : ℝ) : q t = wave t (-1) := by simp [q,wave]

theorem generator (x : X) :
    action.speed x = (1,Complex.I * x.2.1,0) := by
  have hd : HasDerivAt (fun t : ℝ => q t) Complex.I 0 := by
    simp only [exponential]
    simpa [wave] using wave_deriv (-1) 0
  exact ((curve x).hasDerivAt_iff.mpr ((hasDerivAt_id' (0:ℝ)).prodMk
    (((hd.mul_const x.2.1).sub_const x.2.1).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))))).deriv

theorem cartesian (x : X) :
    (action.speed x).2.1.re = -x.2.1.im ∧ (action.speed x).2.1.im = x.2.1.re := by
  rw [generator]; simp

theorem interval (x : X) :
    metric4 (action.speed x) (action.speed x) = -1 + ‖x.2.1‖^2 := by
  rw [generator,components]
  simp only [real_inner_self_eq_norm_sq,norm_mul,Complex.norm_I,one_mul,
    mul_zero,add_zero]
  ring

theorem causal (x : X) :
    metric4 (action.speed x) (action.speed x) < 0 ↔ ‖x.2.1‖ < 1 := by
  rw [interval]
  constructor <;> intro h <;> nlinarith [norm_nonneg x.2.1]

theorem phase (t : ℝ) : q t = 1 ↔ Multiple (2*π) t := by
  rw [exponential,wave_turns,mul_neg_one]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨-n,by rw [Int.cast_neg]; linarith⟩
  · rintro ⟨n,hn⟩
    exact ⟨-n,by rw [Int.cast_neg]; linarith⟩

theorem full_iff (t : ℝ) : (∀ x, action.act t x = x) ↔ Multiple (2*π) t := by
  constructor
  · intro h
    have hq : q t * 1 = 1 :=
      congrArg (fun x : X => x.2.1) (h (0,1,0))
    exact (phase t).mp (by rwa [mul_one] at hq)
  · rintro ⟨n,rfl⟩ x
    exact (action.closed_iff x _).mpr (((action.closed_iff x _).mp (Rotation.global x)).int_mul n)

theorem off_axis (x : X) (hz : x.2.1 ≠ 0) (t : ℝ) :
    action.act t x = x ↔ Multiple (2*π) t := by
  refine ⟨fun h => ?_,fun h => (full_iff t).mpr h x⟩
  have hq : q t * x.2.1 = x.2.1 := congrArg (fun x : X => x.2.1) h
  exact (phase t).mp (mul_right_cancel₀ hz (hq.trans (one_mul _).symm))

theorem on_axis (x : X) (hz : x.2.1 = 0) (t : ℝ) :
    action.act t x = (Cylinder.flow π Space3).act t x := by
  change turn t x = shift π t x
  simp [turn,shift,hz]
  exact Prod.ext hz.symm rfl

theorem event_iff (x : X) (hz : x.2.1 = 0) (t : ℝ) :
    action.act t x = x ↔ Multiple π t := by
  rw [on_axis x hz]
  exact (Cylinder.flow π Space3).all_periods (period π x) t

theorem lapse_one (x : X) (hz : x.2.1 = 0) :
    action.lapse (fun _ => metric4) x = 1 := by
  simp [Orbit.Flow.lapse,interval,hz]

theorem proper_axis (x : X) (hz : x.2.1 = 0) :
    (∫ s in (0:ℝ)..π, action.lapse (fun _ => metric4) (action.act s x)) = π ∧
    IsLeast {τ : ℝ | 0 < τ ∧ action.act (τ / action.lapse (fun _ => metric4) x) x = x} π := by
  have hl : IsLeast (action.returns x) π := least_multiple pi_pos (event_iff x hz)
  have ht : metric4 (action.speed x) (action.speed x) < 0 := by simp [interval,hz]
  have he := (action.proper_period killing ht hl).2
  rw [lapse_one x hz,mul_one] at he
  rw [lapse_one x hz]
  exact ⟨he.1,he.2.2⟩

theorem full_least : IsLeast {s | Geometry.cycle action s} (2*π) :=
  least_multiple (by positivity) full_iff

theorem distinct_push (x : X) (dt : ℝ) (dz : ℂ) (dr : ℝ) :
    action.push π x (dt,dz,dr) = (dt,-dz,dr) ∧
    (Cylinder.flow π Space3).push π x (dt,dz,dr) = (dt,dz,dr) := by
  rw [differential,Cylinder.derivative]
  change (dt,q π * dz,dr) = _ ∧ _
  simp [q,Complex.exp_pi_mul_I]

theorem translation_clock (x : X) (hz : x.2.1 = 0) :
    (Cylinder.flow π Space3).speed x = action.speed x ∧
    (Cylinder.flow π Space3).lapse (fun _ => metric4) x = 1 ∧
    (Cylinder.flow π Space3).Killing (fun _ => metric4) := by
  have he : (Cylinder.flow π Space3).speed x = action.speed x := by
    rw [generator,velocity,hz,mul_zero]; rfl
  refine ⟨he,?_,(Cylinder.flow π Space3).killing_iff.mpr ?_⟩
  · rw [Orbit.Flow.lapse,he]
    exact lapse_one x hz
  · intro y t v w; rw [Cylinder.derivative]; rfl
end Helix
end Detector.Periods

#print axioms Detector.Periods.Helix.exponential
#print axioms Detector.Periods.Helix.generator
#print axioms Detector.Periods.Helix.cartesian
#print axioms Detector.Periods.Helix.interval
#print axioms Detector.Periods.Helix.causal
#print axioms Detector.Periods.Helix.phase
#print axioms Detector.Periods.Helix.full_iff
#print axioms Detector.Periods.Helix.off_axis
#print axioms Detector.Periods.Helix.on_axis
#print axioms Detector.Periods.Helix.event_iff
#print axioms Detector.Periods.Helix.lapse_one
#print axioms Detector.Periods.Helix.proper_axis
#print axioms Detector.Periods.Helix.full_least
#print axioms Detector.Periods.Helix.distinct_push
#print axioms Detector.Periods.Helix.translation_clock
