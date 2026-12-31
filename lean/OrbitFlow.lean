import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Centered local coordinates. Only germs enter the definitions. The maps used
outside a chart domain can be arbitrary. No transport or isometry is postulated. -/
open Filter Topology
noncomputable section
set_option maxHeartbeats 1000000
namespace Detector.Orbit
variable {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Flow (M E : Type*) [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E] where
  act : ℝ → M → M
  zero : ∀ x, act 0 x = x
  add : ∀ t s x, act (t+s) x = act t (act s x)
  time : ∀ x, Continuous (fun t => act t x)
  space : ∀ t, Continuous (act t)
  coord : M → M → E
  point : M → E → M
  center : ∀ x, coord x x = 0
  at_zero : ∀ x, point x 0 = x
  point_cont : ∀ x, ContinuousAt (point x) 0
  left : ∀ x, ∀ᶠ y in 𝓝 x, point x (coord x y) = y
  right : ∀ x, ∀ᶠ v in 𝓝 (0:E), coord x (point x v) = v
  spatial : ∀ t x, DifferentiableAt ℝ (fun v => coord (act t x) (act t (point x v))) 0
  temporal : ∀ x, DifferentiableAt ℝ (fun t => coord x (act t x)) 0

abbrev MetricForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ
namespace Flow
variable (F : Flow M E)
def localMap (t : ℝ) (x : M) (v : E) := F.coord (F.act t x) (F.act t (F.point x v))
def push (t : ℝ) (x : M) := fderiv ℝ (F.localMap t x) 0
def speed (x : M) := deriv (fun t => F.coord x (F.act t x)) 0

theorem based (t : ℝ) (x : M) : F.localMap t x 0 = 0 := by
  rw [localMap,F.at_zero,F.center]

theorem D (t : ℝ) (x : M) : HasFDerivAt (F.localMap t x) (F.push t x) 0 :=
  (F.spatial t x).hasFDerivAt

theorem push_zero (x : M) : F.push 0 x = ContinuousLinearMap.id ℝ E := by
  have h : F.localMap 0 x =ᶠ[𝓝 (0:E)] id := by
    filter_upwards [F.right x] with v hv
    simp only [localMap,F.zero,hv,id_eq]
  exact h.fderiv_eq.trans (hasFDerivAt_id (𝕜 := ℝ) (0:E)).fderiv

theorem push_add (t s : ℝ) (x : M) :
    F.push (t+s) x = (F.push t (F.act s x)).comp (F.push s x) := by
  have ht := F.D t (F.act s x)
  have he : F.localMap (t+s) x =ᶠ[𝓝 (0:E)] F.localMap t (F.act s x) ∘ F.localMap s x := by
    have hc : Tendsto (fun v => F.act s (F.point x v)) (𝓝 0) (𝓝 (F.act s x)) := by
      simpa only [ContinuousAt,Function.comp_def,F.at_zero] using
        ((F.space s).continuousAt.comp (F.point_cont x))
    filter_upwards [hc.eventually (F.left (F.act s x))] with v hv
    simp only [localMap,Function.comp_apply,F.add,hv]
  exact he.fderiv_eq.trans ((show HasFDerivAt _ _ (F.localMap s x 0) by
    rw [F.based]; exact ht).comp (0:E) (F.D s x)).fderiv

theorem push_inverse (t : ℝ) (x : M) (v : E) :
    F.push (-t) (F.act t x) (F.push t x v) = v := by
  change ((F.push (-t) (F.act t x)).comp (F.push t x)) v = _
  rw [← F.push_add,neg_add_cancel,F.push_zero]; rfl

theorem tangent (x : M) (t : ℝ) :
    HasDerivAt (fun s => F.coord (F.act t x) (F.act s x)) (F.speed (F.act t x)) t := by
  have h : HasDerivAt (fun r => F.coord (F.act t x) (F.act r (F.act t x)))
      (F.speed (F.act t x)) (t-t) := by
    rw [sub_self]; exact (F.temporal _).hasDerivAt
  simpa only [Function.comp_def,← F.add,sub_add_cancel,one_smul] using
    h.scomp (h := fun r : ℝ => r-t) t ((hasDerivAt_id' t).sub_const t)

theorem push_generator (t : ℝ) (x : M) :
    F.push t x (F.speed x) = F.speed (F.act t x) := by
  let a := fun s => F.coord x (F.act s x)
  have hD : HasFDerivAt (F.localMap t x) (F.push t x) (a 0) := by
    simp only [a,F.zero,F.center]; exact F.D t x
  have he : F.localMap t x ∘ a =ᶠ[𝓝 (0:ℝ)] fun s => F.coord (F.act t x) (F.act s (F.act t x)) := by
    have ht : Tendsto (fun s => F.act s x) (𝓝 0) (𝓝 x) := by
      simpa only [ContinuousAt,F.zero] using (F.time x).continuousAt (x := 0)
    filter_upwards [ht.eventually (F.left x)] with s hs
    simp only [localMap,Function.comp_apply,a,hs,← F.add,add_comm t s]
  exact (he.hasDerivAt_iff.mp
    (hD.comp_hasDerivAt 0 (show HasDerivAt a (F.speed x) 0 from
      (F.temporal x).hasDerivAt))).deriv.symm

def pull (g : M → MetricForm E) (x : M) (v w : E) (s : ℝ) :=
  g (F.act s x) (F.push s x v) (F.push s x w)

/-- Vanishing Lie derivative, tested only at time zero, for every base point. -/
def Killing (g : M → MetricForm E) : Prop :=
  ∀ x v w, HasDerivAt (F.pull g x v w) 0 0

theorem propagated {g : M → MetricForm E} (hk : F.Killing g) (x : M) (v w : E) (t : ℝ) :
    HasDerivAt (F.pull g x v w) 0 t := by
  have h := hk (F.act t x) (F.push t x v) (F.push t x w)
  have h' : HasDerivAt (F.pull g (F.act t x) (F.push t x v) (F.push t x w)) 0 (t-t) := by
    rw [sub_self]; exact h
  have he : F.pull g (F.act t x) (F.push t x v) (F.push t x w) ∘ (fun s => s-t) =
      F.pull g x v w := by
    funext s
    conv => rhs; rw [← sub_add_cancel s t]
    simp only [Function.comp_apply,pull,F.add,F.push_add,ContinuousLinearMap.comp_apply]
  simpa only [he,smul_zero] using h'.scomp (h := fun r : ℝ => r-t) t ((hasDerivAt_id' t).sub_const t)

theorem isometry {g : M → MetricForm E} (hk : F.Killing g) (x : M) (t : ℝ) (v w : E) :
    g (F.act t x) (F.push t x v) (F.push t x w) = g x v w := by
  have h := F.propagated hk x v w
  have he := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
    (fun s => (h s).deriv) t 0
  simpa only [pull,F.zero,F.push_zero,ContinuousLinearMap.id_apply] using he

theorem killing_iff {g : M → MetricForm E} : F.Killing g ↔
    ∀ x t v w, g (F.act t x) (F.push t x v) (F.push t x w) = g x v w := by
  refine ⟨F.isometry,fun h x v w => ?_⟩
  have he : F.pull g x v w = fun _ => g x v w := funext fun t => h x t v w
  rw [he]; exact hasDerivAt_const _ _

theorem constant_norm {g : M → MetricForm E} (hk : F.Killing g) (x : M) (t : ℝ) :
    g (F.act t x) (F.speed (F.act t x)) (F.speed (F.act t x)) = g x (F.speed x) (F.speed x) := by
  simpa only [F.push_generator] using F.isometry hk x t (F.speed x) (F.speed x)
end Flow
end Detector.Orbit

#print axioms Detector.Orbit.Flow.based
#print axioms Detector.Orbit.Flow.D
#print axioms Detector.Orbit.Flow.push_zero
#print axioms Detector.Orbit.Flow.push_add
#print axioms Detector.Orbit.Flow.push_inverse
#print axioms Detector.Orbit.Flow.tangent
#print axioms Detector.Orbit.Flow.push_generator
#print axioms Detector.Orbit.Flow.propagated
#print axioms Detector.Orbit.Flow.isometry
#print axioms Detector.Orbit.Flow.killing_iff
#print axioms Detector.Orbit.Flow.constant_norm
