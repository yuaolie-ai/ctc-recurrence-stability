import PeriodRotation
/-! A joint check of all rows of Figure 1, their minima, and every marked
or unmarked tick. The third row is a candidate on the covering line. -/
open Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Periods
open Detector.Orbit Detector.Orbit.Seam Detector.Generator

namespace Figure
open Real Levels Detector.Orbit.Rotation Detector.Orbit.Cylinder

def event (t : ℝ) : Prop := action.act t 0 = 0
def whole (t : ℝ) : Prop := ∀ x, action.act t x = x
def allStates (t : ℝ) : Prop := Scalar (U (2/3) t)
def together (t : ℝ) : Prop := event t ∧ whole t ∧ allStates t

theorem rows (t : ℝ) :
    (event t ↔ Multiple π t) ∧
    (whole t ↔ Multiple (2*π) t) ∧
    (allStates t ↔ Multiple (3*π) t) :=
  ⟨Helix.event_iff 0 rfl t,Helix.full_iff t,illustration t⟩

theorem minima :
    IsLeast {t | 0<t ∧ event t} π ∧
    IsLeast {t | 0<t ∧ whole t} (2*π) ∧
    IsLeast {t | 0<t ∧ allStates t} (3*π) :=
  ⟨least_multiple pi_pos (fun t => (rows t).1),
   least_multiple (by positivity) (fun t => (rows t).2.1),
   least_multiple (by positivity) (fun t => (rows t).2.2)⟩

theorem tick (m n : ℤ) : Multiple ((m:ℝ)*π) ((n:ℝ)*π) ↔ m ∣ n := by
  constructor
  · rintro ⟨k,h⟩
    rw [← mul_assoc,mul_comm (k:ℝ)] at h
    have he := mul_right_cancel₀ pi_ne_zero h
    exact ⟨k,by exact_mod_cast he⟩
  · rintro ⟨k,h⟩
    refine ⟨k,?_⟩
    rw [h,Int.cast_mul]; ring

theorem marks (n : ℤ) :
    event ((n:ℝ)*π) ∧ (whole ((n:ℝ)*π) ↔ 2 ∣ n) ∧
    (allStates ((n:ℝ)*π) ↔ 3 ∣ n) := by
  obtain ⟨h1,h2,h3⟩ := rows ((n:ℝ)*π)
  refine ⟨h1.mpr ⟨n,rfl⟩, h2.trans ?_,h3.trans ?_⟩
  · simpa only [Int.cast_ofNat] using tick 2 n
  · simpa only [Int.cast_ofNat] using tick 3 n

theorem common (t : ℝ) : together t ↔ Multiple (6*π) t := by
  constructor
  · rintro ⟨ha,hb,hc⟩
    obtain ⟨n,rfl⟩ := (rows t).1.mp ha
    have h2 := (marks n).2.1.mp hb
    have h3 := (marks n).2.2.mp hc
    have h6 : (6:ℤ) ∣ n := by omega
    simpa only [Int.cast_ofNat] using (tick 6 n).mpr h6
  · rintro ⟨n,rfl⟩
    have he : (n:ℝ)*(6*π) = (((6*n:ℤ):ℝ)*π) := by push_cast; ring
    rw [he]
    obtain ⟨a,b,c⟩ := marks (6*n)
    exact ⟨a,b.mpr (by omega),c.mpr (by omega)⟩

theorem common_least : IsLeast {t | 0 < t ∧ together t} (6*π) :=
  least_multiple (by positivity) common

theorem counts (T : ℝ) (n : ℤ) (ht : T = (n:ℝ)*π) :
    signal (2/3) T = Real.sin ((n:ℝ)*π/3)^2 := by
  rw [transmission,ht]; ring_nf

theorem first_two :
    event π ∧ ¬ whole π ∧ ¬ allStates π ∧
    whole (2*π) ∧ ¬ allStates (2*π) ∧ signal (2/3) π = 3/4 ∧
    signal (2/3) (2*π) = 3/4 := by
  have h := marks 1
  have k := marks 2
  norm_num at h k
  refine ⟨h.1,h.2.1,h.2.2,k.2.1,k.2.2,reading_pi,?_⟩
  rw [transmission,show 2 * π * (2/3) / 2 = π - π/3 by ring,
    Real.sin_pi_sub,Real.sin_pi_div_three,div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem complete :
    action.Killing (fun _ => metric4) ∧ action.lapse (fun _ => metric4) 0 = 1 ∧
    (∫ t in (0:ℝ)..π, action.lapse (fun _ => metric4) (action.act t 0)) = π ∧
    Autonomous (fun x y => y = H (2/3) x) (U (2/3)) ∧
    IsLeast {t | 0<t ∧ event t} π ∧ IsLeast {t | 0<t ∧ whole t} (2*π) ∧
    IsLeast {t | 0<t ∧ allStates t} (3*π) ∧
    (¬∃ z : ℂ, U (2/3) π input = z • input) ∧ signal (2/3) π = 3/4 ∧
    IsLeast {t | 0<t ∧ together t} (6*π) :=
  ⟨killing,Helix.lapse_one 0 rfl,(Helix.proper_axis 0 rfl).1,dynamics _,
    minima.1,minima.2.1,minima.2.2,mismatch,reading_pi,common_least⟩
end Figure
end Detector.Periods

#print axioms Detector.Periods.Figure.rows
#print axioms Detector.Periods.Figure.minima
#print axioms Detector.Periods.Figure.tick
#print axioms Detector.Periods.Figure.marks
#print axioms Detector.Periods.Figure.common
#print axioms Detector.Periods.Figure.common_least
#print axioms Detector.Periods.Figure.counts
#print axioms Detector.Periods.Figure.first_two
#print axioms Detector.Periods.Figure.complete
