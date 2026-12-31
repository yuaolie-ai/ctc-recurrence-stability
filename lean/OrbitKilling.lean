import OrbitLocal
import OrbitPeriod

/-! Convert between a fixed chart and recentered frames by the actual
Jacobian of the change of coordinates. No invariance of the tensor is
part of SmoothAt. -/
open Filter Topology
noncomputable section
set_option maxHeartbeats 1000000
namespace Detector.Orbit
variable {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Flow
open Charts
variable (F : Flow M E) (g : M → MetricForm E)
def fixed (x : M) (a : ℝ × E) := F.coord x (F.act a.1 (F.point x a.2))
def changeAt (x : M) (z : E) := F.coord (F.point x z) ∘ F.point x
def jac (x : M) (z : E) := fderiv ℝ (F.changeAt x z) z
def metric (x : M) (z : E) : MetricForm E :=
  (g (F.point x z)).bilinearComp (F.jac x z) (F.jac x z)

structure SmoothAt (x : M) : Prop where
  action : ContDiffAt ℝ 2 (F.fixed x) (0,0)
  tensor : DifferentiableAt ℝ (F.metric g x) 0
  overlap : ∀ᶠ z in 𝓝 (0:E), DifferentiableAt ℝ (F.changeAt x z) z

theorem fixed_zero (x : M) : F.fixed x (0,0) = 0 := by
  simp only [fixed,F.zero,F.at_zero,F.center]

theorem spatial_id (x : M) (h : ContDiffAt ℝ 2 (F.fixed x) (0,0)) (v : E) :
    Charts.spatial (F.fixed x) 0 v = v := by
  rw [← space_deriv _ _ (h.differentiableAt (by norm_num))]
  have he : (fun z => F.fixed x (0,z)) =ᶠ[𝓝 (0:E)] id := by
    filter_upwards [F.right x] with z hz
    simp only [fixed,F.zero,hz,id_eq]
  rw [he.fderiv_eq,(hasFDerivAt_id (𝕜 := ℝ) (0:E)).fderiv]; rfl

theorem center_velocity (x : M) (h : ContDiffAt ℝ 2 (F.fixed x) (0,0)) :
    field (F.fixed x) 0 = F.speed x := by
  symm
  simpa only [fixed,F.at_zero,speed] using (path_deriv _ h).deriv

theorem center_metric (x : M) : F.metric g x 0 = g x := by
  have he : F.changeAt x (0:E) =ᶠ[𝓝 (0:E)] id := by
    simpa only [changeAt,F.at_zero,Function.comp_def,EventuallyEq,id_eq] using F.right x
  have hj : F.jac x 0 = ContinuousLinearMap.id ℝ E :=
    he.fderiv_eq.trans (hasFDerivAt_id (𝕜 := ℝ) (0:E)).fderiv
  unfold metric
  rw [F.at_zero,hj]
  rfl

theorem express (x : M) (h : F.SmoothAt g x) (v w : E) :
    F.pull g x v w =ᶠ[𝓝 (0:ℝ)] fun t =>
      F.metric g x (F.fixed x (t,0)) (Charts.spatial (F.fixed x) t v)
        (Charts.spatial (F.fixed x) t w) := by
  have hT : Tendsto (fun t => F.act t x) (𝓝 0) (𝓝 x) := by
    simpa only [ContinuousAt,F.zero] using (F.time x).continuousAt (x := 0)
  have hc : Tendsto (fun t => F.fixed x (t,0)) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt,F.fixed_zero] using (path_deriv _ h.action).continuousAt
  have ha : Tendsto (fun t : ℝ => (t,(0:E))) (𝓝 0) (𝓝 (0,0)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hu : ∀ᶠ y in 𝓝 x, ∀ᶠ a in 𝓝 y, F.point x (F.coord x a) = a :=
    eventually_eventually_nhds.mpr (F.left x)
  filter_upwards [hc.eventually h.overlap, hT.eventually hu,
    ha.eventually (h.action.eventually (by simp))] with t hd hin h2
  let z := F.fixed x (t,0)
  have hy : F.point x z = F.act t x := by
    simpa only [z,fixed,F.at_zero] using hin.self_of_nhds
  let a := fun r : E => F.fixed x (t,r)
  have hdA : DifferentiableAt ℝ (F.fixed x) (t,0) := h2.differentiableAt (by norm_num)
  have hda : DifferentiableAt ℝ a 0 :=
    hdA.comp (f := fun r : E => (t,r)) 0
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have hEq : F.localMap t x =ᶠ[𝓝 (0:E)] F.changeAt x z ∘ a := by
    have ht : Tendsto (fun r => F.act t (F.point x r)) (𝓝 0) (𝓝 (F.act t x)) := by
      simpa only [ContinuousAt,Function.comp_def,F.at_zero] using
        ((F.space t).continuousAt.comp (F.point_cont x))
    filter_upwards [ht.eventually hin] with r hr
    simp only [Function.comp_apply,changeAt,hy,a,localMap,fixed,hr]
  have hj : F.push t x = (F.jac x z).comp (fderiv ℝ a 0) :=
    hEq.fderiv_eq.trans (fderiv_comp (𝕜 := ℝ) (f := a) 0 hd hda)
  have hv (u : E) : F.push t x u = F.jac x z (Charts.spatial (F.fixed x) t u) := by
    rw [hj,ContinuousLinearMap.comp_apply,← space_deriv _ _ hdA]
  change g (F.act t x) (F.push t x v) (F.push t x w) =
    g (F.point x z) (F.jac x z _) (F.jac x z _)
  rw [hy,hv,hv]

theorem lie_formula (x : M) (h : F.SmoothAt g x) (v w : E) :
    HasDerivAt (F.pull g x v w) (equation (F.fixed x) (F.metric g x) v w) 0 :=
  (F.express g x h v w).hasDerivAt_iff.mpr
    (three_terms _ h.action (F.fixed_zero x) (F.spatial_id x h.action) _ h.tensor v w)

def KillingPDE : Prop := ∀ x v w, equation (F.fixed x) (F.metric g x) v w = 0

theorem from_PDE (hs : ∀ x, F.SmoothAt g x) : F.KillingPDE g ↔ F.Killing g := by
  constructor
  · intro h x v w
    exact h x v w ▸ F.lie_formula g x (hs x) v w
  · intro h x v w
    exact (F.lie_formula g x (hs x) v w).unique (h x v w)

theorem local_global (hs : ∀ x, F.SmoothAt g x) : F.KillingPDE g ↔
    ∀ x t v w, g (F.act t x) (F.push t x v) (F.push t x w) = g x v w :=
  (F.from_PDE g hs).trans F.killing_iff

/-- The covariant form in a metric compatible torsion free connection.
The cancellation only uses symmetry of the connection coefficients. -/
theorem covariant (x : M) (Γ : E → E → E) (sym : ∀ v w, Γ v w = Γ w v)
    (compatible : ∀ u v w, fderiv ℝ (F.metric g x) 0 u v w =
      g x (Γ u v) w + g x v (Γ u w)) (v w : E) :
    let X := field (F.fixed x)
    let nabla := fun u => fderiv ℝ X 0 u + Γ u (X 0)
    equation (F.fixed x) (F.metric g x) v w = g x (nabla v) w + g x v (nabla w) := by
  dsimp only [equation]
  rw [compatible,F.center_metric,sym _ v,sym _ w]
  simp only [map_add,ContinuousLinearMap.add_apply]
  ring
end Flow
end Detector.Orbit

#print axioms Detector.Orbit.Flow.fixed_zero
#print axioms Detector.Orbit.Flow.spatial_id
#print axioms Detector.Orbit.Flow.center_velocity
#print axioms Detector.Orbit.Flow.center_metric
#print axioms Detector.Orbit.Flow.express
#print axioms Detector.Orbit.Flow.lie_formula
#print axioms Detector.Orbit.Flow.from_PDE
#print axioms Detector.Orbit.Flow.local_global
#print axioms Detector.Orbit.Flow.covariant
