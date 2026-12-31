import OrbitCylinder
import OrbitSeam
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-! Periodic Killing action on the same flat 3+1 geometry, with an exceptional
orbit. A return at one event need not have identity differential. -/
open Filter Topology Real
noncomputable section
set_option maxHeartbeats 1600000
namespace Detector.Orbit.Rotation
open Cylinder
local instance posPi : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
abbrev Space3 := ℂ × ℝ
abbrev X := Event Real.pi Space3
abbrev Tangent := ℝ × Space3

def q (t : ℝ) := Complex.exp ((t:ℂ) * Complex.I)
def turn (t : ℝ) (x : X) : X := ((t : AddCircle Real.pi) + x.1, q t * x.2.1,x.2.2)
def lin (t : ℝ) : Tangent →L[ℝ] Tangent where
  toFun v := (v.1,q t * v.2.1,v.2.2)
  map_add' v w := by simp [mul_add]
  map_smul' a v := by simp [mul_left_comm]
  cont := by fun_prop

theorem moving_chart (x : X) (t : ℝ) :
    (fun v => chart Real.pi (turn t x) (turn t (pt Real.pi x v))) =ᶠ[𝓝 (0:Tangent)] lin t := by
  have hc : Tendsto (Prod.fst : Tangent → ℝ) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt
  filter_upwards [hc.eventually (lift_local Real.pi)] with v hv
  change _ = (v.1,q t * v.2.1,v.2.2)
  simp only [turn,chart,pt,add_sub_add_left_eq_sub,add_sub_cancel_right,hv,
    Prod.fst_add,Prod.snd_add,Prod.mk_sub_mk,mul_add]

theorem curve (x : X) :
    (fun t => chart Real.pi x (turn t x)) =ᶠ[𝓝 (0:ℝ)]
      fun t => (t,q t * x.2.1 - x.2.1,(0:ℝ)) := by
  filter_upwards [lift_local Real.pi] with t ht
  simp only [turn,chart,add_sub_cancel_right,ht]
  ext <;> simp

def action : Flow X Tangent where
  act := turn
  zero x := by simp [turn,AddCircle.coe_zero,q]
  add t s x := by simp only [turn,AddCircle.coe_add,q,Complex.ofReal_add,
    add_mul,Complex.exp_add,add_assoc,mul_assoc]
  time x := by
    exact ((AddCircle.continuous_mk' Real.pi).add continuous_const).prodMk
      (show Continuous (fun t => (q t * x.2.1,x.2.2)) by unfold q; fun_prop)
  space t := by unfold turn; fun_prop
  coord := chart Real.pi
  point := pt Real.pi
  center x := by simp [chart,rep_zero]
  at_zero x := by simp [pt,AddCircle.coe_zero]
  point_cont x := (Cylinder.flow Real.pi Space3).point_cont x
  left x := (Cylinder.flow Real.pi Space3).left x
  right x := chart_pt Real.pi x
  spatial t x := (lin t).differentiableAt.congr_of_eventuallyEq (moving_chart x t)
  temporal x := by
    have h : DifferentiableAt ℝ (fun t : ℝ => (t,q t * x.2.1 - x.2.1,(0:ℝ))) 0 := by
      have hi : DifferentiableAt ℝ (fun t : ℝ => (t:ℂ)) 0 := Complex.ofRealCLM.differentiableAt
      exact differentiableAt_id.prodMk (((((hi.mul_const Complex.I).cexp).mul_const x.2.1).sub_const x.2.1).prodMk (differentiableAt_const _))
    exact h.congr_of_eventuallyEq (curve x)

theorem differential (x : X) (t : ℝ) : action.push t x = lin t :=
  (moving_chart x t).fderiv_eq.trans (lin t).hasFDerivAt.fderiv

def metric4 : MetricForm Tangent :=
  let P := ContinuousLinearMap.fst ℝ ℝ Space3
  let Q := ContinuousLinearMap.snd ℝ ℝ Space3
  let Z := (ContinuousLinearMap.fst ℝ ℂ ℝ).comp Q
  let R := (ContinuousLinearMap.snd ℝ ℂ ℝ).comp Q
  (show ℂ →L[ℝ] ℂ →L[ℝ] ℝ from innerSL ℝ).bilinearComp Z Z +
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp R R -
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp P P

open scoped RealInnerProductSpace
theorem components (v w : Tangent) :
    metric4 v w = ⟪v.2.1,w.2.1⟫ + v.2.2*w.2.2 - v.1*w.1 := rfl

theorem rotation_isometry (t : ℝ) (z w : ℂ) : ⟪q t * z,q t * w⟫ = ⟪z,w⟫ := by
  have hn : ‖q t‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hp := norm_add_sq_real (q t * z) (q t * w)
  rw [← mul_add,norm_mul,norm_mul,norm_mul,hn,one_mul,one_mul,one_mul] at hp
  linarith [norm_add_sq_real z w]

theorem killing : action.Killing (fun _ => metric4) := by
  apply action.killing_iff.mpr
  intro x t v w
  rw [differential,components,components]
  exact congrArg (fun r => r + v.2.2*w.2.2 - v.1*w.1) (rotation_isometry t v.2.1 w.2.1)

theorem global (x : X) : action.act (2*Real.pi) x = x := by
  have ht : ((2*Real.pi : ℝ) : AddCircle Real.pi) = 0 := by
    rw [two_mul,AddCircle.coe_add,AddCircle.coe_period,add_zero]
  change turn _ x = x
  simp [turn,ht,q,Complex.exp_two_pi_mul_I]

theorem axis : IsLeast (action.returns 0) Real.pi := by
  have he (t : ℝ) : action.act t 0 = (Cylinder.flow Real.pi Space3).act t 0 := by
    change turn t 0 = shift _ t 0
    simp [turn,shift]
  have hs : action.returns 0 = (Cylinder.flow Real.pi Space3).returns 0 := by
    ext t; simp only [Flow.returns,Set.mem_setOf_eq,he]
  rw [hs]
  exact period _ _

theorem axis_speed : action.speed 0 = (1,0,0) := by
  have he : (fun t => action.coord 0 (action.act t 0)) =ᶠ[𝓝 (0:ℝ)]
      fun t : ℝ => (t,(0:Space3)) := by
    simpa using curve 0
  exact (he.hasDerivAt_iff.mpr ((hasDerivAt_id' (0:ℝ)).prodMk
    (hasDerivAt_const (0:ℝ) (0:Space3)))).deriv

theorem shorter_orbit :
    action.Killing (fun _ => metric4) ∧
    metric4 (action.speed 0) (action.speed 0) < 0 ∧
    IsLeast (action.returns 0) Real.pi ∧
    (∀ x, action.act (2*Real.pi) x = x) ∧
    action.push (2*Real.pi) 0 = ContinuousLinearMap.id ℝ Tangent ∧
    action.push Real.pi 0 (0,1,0) = (0,-1,0) ∧
    action.push Real.pi 0 ≠ ContinuousLinearMap.id ℝ Tangent := by
  have flip : action.push Real.pi 0 (0,1,0) = (0,-1,0) := by
    rw [differential]
    change ((0:ℝ),q Real.pi * 1,(0:ℝ)) = _
    simp [q,Complex.exp_pi_mul_I]
  refine ⟨killing,by simp [axis_speed,components],axis,global,action.full_period global _,flip,?_⟩
  intro h
  rw [h,ContinuousLinearMap.id_apply] at flip
  norm_num at flip
end Detector.Orbit.Rotation

#print axioms Detector.Orbit.Rotation.moving_chart
#print axioms Detector.Orbit.Rotation.curve
#print axioms Detector.Orbit.Rotation.differential
#print axioms Detector.Orbit.Rotation.components
#print axioms Detector.Orbit.Rotation.rotation_isometry
#print axioms Detector.Orbit.Rotation.killing
#print axioms Detector.Orbit.Rotation.global
#print axioms Detector.Orbit.Rotation.axis
#print axioms Detector.Orbit.Rotation.axis_speed
#print axioms Detector.Orbit.Rotation.shorter_orbit
