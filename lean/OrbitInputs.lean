import OrbitCylinder
/-! Independence tests and the invariance of the proper period under
positive rescaling of the flow parameter. -/
open Filter Topology
noncomputable section
set_option maxHeartbeats 1000000
namespace Detector.Orbit
variable {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Flow
variable (F : Flow M E)

def rescale (a : ℝ) : Flow M E where
  act t := F.act (a*t)
  zero x := by rw [mul_zero,F.zero]
  add t s x := by rw [mul_add,F.add]
  time x := (F.time x).comp (continuous_const.mul continuous_id)
  space _ := F.space _
  coord := F.coord
  point := F.point
  center := F.center
  at_zero := F.at_zero
  point_cont := F.point_cont
  left := F.left
  right := F.right
  spatial _ := F.spatial _
  temporal x := by
    have h : DifferentiableAt ℝ (fun t => F.coord x (F.act t x)) (a*0) := by
      rw [mul_zero]; exact F.temporal x
    exact h.comp (f := fun t => a*t) 0 (differentiableAt_const _ |>.mul differentiableAt_id)

theorem new_speed (a : ℝ) (x : M) : (F.rescale a).speed x = a • F.speed x := by
  have h : HasDerivAt (fun t => F.coord x (F.act t x)) (F.speed x) (a*0) := by
    rw [mul_zero]; exact (F.temporal x).hasDerivAt
  have h' : HasDerivAt (fun t => a*t) a 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0:ℝ)).const_mul a
  exact (h.scomp (h := fun t => a*t) 0 h').deriv

theorem rescaled_period {g : M → MetricForm E} {L a : ℝ} {x : M}
    (hk : F.Killing g) (ha : 0 < a) (hL : IsLeast (F.returns x) L) :
    (F.rescale a).Killing g ∧ IsLeast ((F.rescale a).returns x) (L/a) ∧
    (L/a) * (F.rescale a).lapse g x = L * F.lapse g x := by
  refine ⟨(F.rescale a).killing_iff.mpr (fun y t => F.isometry hk y (a*t)),
    ⟨⟨div_pos hL.1.1 ha,?_⟩,?_⟩,?_⟩
  · change F.act (a*(L/a)) x = x
    rw [mul_div_cancel₀ _ ha.ne']; exact hL.1.2
  · rintro t ⟨ht,he⟩
    rw [div_le_iff₀ ha,mul_comm t a]
    exact hL.2 ⟨mul_pos ha ht,he⟩
  · simp only [lapse,new_speed,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [show -(a*(a*g x (F.speed x) (F.speed x))) = a^2 * -g x (F.speed x) (F.speed x) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le]
    field_simp
    ring

end Flow

namespace Inputs
open Cylinder

/-- The noncompact Minkowski time translation has no positive return. -/
abbrev V4 := ℝ × Space
def translation : Flow V4 V4 where
  act t x := (t+x.1,x.2)
  zero x := by simp
  add t s x := by simp only [add_assoc]
  time x := (continuous_id.add continuous_const).prodMk continuous_const
  space t := (continuous_const.add continuous_fst).prodMk continuous_snd
  coord x y := y-x
  point x v := v+x
  center := sub_self
  at_zero := zero_add
  point_cont x := (continuous_id.add continuous_const).continuousAt
  left _ := Eventually.of_forall fun _ => sub_add_cancel _ _
  right _ := Eventually.of_forall fun _ => add_sub_cancel_right _ _
  spatial t x := by
    have he : (fun v : V4 => (t+(v+x).1,(v+x).2) - (t+x.1,x.2)) = id := by
      funext v
      simp only [Prod.mk_sub_mk,Prod.fst_add,Prod.snd_add,add_sub_add_left_eq_sub,
        add_sub_cancel_right,id_eq,Prod.mk.eta]
    rw [he]; exact differentiableAt_id
  temporal x := (differentiableAt_id.add_const x.1 |>.prodMk
    (differentiableAt_const x.2)).sub_const x

theorem noncompact (x : V4) :
    translation.Killing (fun _ => eta Space) ∧
    eta Space (translation.speed x) (translation.speed x) = -1 ∧
    translation.returns x = ∅ := by
  refine ⟨translation.killing_iff.mpr ?_,?_,?_⟩
  · intro y t v w
    have he : translation.localMap t y = id := by
      funext u
      change (t+(u+y).1,(u+y).2) - (t+y.1,y.2) = u
      simp only [Prod.mk_sub_mk,Prod.fst_add,Prod.snd_add,add_sub_add_left_eq_sub,
        add_sub_cancel_right,Prod.mk.eta]
    simp only [Flow.push,he,(hasFDerivAt_id (𝕜 := ℝ) (0:V4)).fderiv,
      ContinuousLinearMap.id_apply]
  · have he : (fun t => translation.coord x (translation.act t x)) = fun t : ℝ => (t,(0:Space)) := by
      funext t
      change (t+x.1,x.2) - x = _
      exact Prod.ext (add_sub_cancel_right _ _) (sub_self _)
    have hv : translation.speed x = (1,0) := by
      rw [Flow.speed,he]
      exact ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:Space))).deriv
    simp [hv,eta_apply]
  · apply Set.Subset.antisymm _ (Set.empty_subset _)
    rintro t ⟨ht,he⟩
    exfalso
    have heq : t+x.1 = x.1 := congrArg Prod.fst he
    exact ht.ne' (add_right_cancel (heq.trans (zero_add _).symm))

/-- In 1+1 dimensions the sign-reversed form has time along the real line
and space along the circle. The periodic generator is spacelike. -/
theorem spatial_circle (L : ℝ) [Fact (0 < L)] (x : Event L ℝ) :
    (flow L ℝ).Killing (fun _ => -eta ℝ) ∧ IsLeast ((flow L ℝ).returns x) L ∧
    (-eta ℝ) ((flow L ℝ).speed x) ((flow L ℝ).speed x) = 1 := by
  refine ⟨(flow L ℝ).killing_iff.mpr ?_,period L x,?_⟩
  · intro y t v w; rw [derivative]; rfl
  · simp only [ContinuousLinearMap.neg_apply,flat_timelike,neg_neg]
end Inputs
end Detector.Orbit

#print axioms Detector.Orbit.Flow.new_speed
#print axioms Detector.Orbit.Flow.rescaled_period
#print axioms Detector.Orbit.Inputs.noncompact
#print axioms Detector.Orbit.Inputs.spatial_circle
