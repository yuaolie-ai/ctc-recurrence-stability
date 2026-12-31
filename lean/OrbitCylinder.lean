import OrbitKilling
import Mathlib.Topology.Instances.AddCircle
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
/-! A time translation on a genuine compact-time quotient. Only time
is periodic. A local lift avoids differentiating across a branch cut. -/
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000
namespace Detector.Orbit.Cylinder

variable (L : ℝ) [hL : Fact (0 < L)]
variable {V : Type*} [NormedAddCommGroup V]
abbrev Event (L : ℝ) (V : Type*) := AddCircle L × V
def rep (a : AddCircle L) : ℝ := (AddCircle.equivIco L (-L/2) a).val

theorem lift_back (a : AddCircle L) : (rep L a : AddCircle L) = a :=
  (AddCircle.equivIco L (-L/2)).symm_apply_apply a

theorem lift_local : ∀ᶠ s : ℝ in 𝓝 0, rep L (s : AddCircle L) = s := by
  have h := hL.out
  filter_upwards [Ioo_mem_nhds (show -L/2 < 0 by linarith) (show (0:ℝ) < -L/2 + L by linarith)] with s hs
  exact AddCircle.liftIco_coe_apply (f := id) (a := -L/2) (p := L) ⟨hs.1.le,hs.2⟩

theorem rep_zero : rep L 0 = 0 := by
  simpa only [AddCircle.coe_zero] using (lift_local L).self_of_nhds

def shift (t : ℝ) (x : Event L V) : Event L V := ((t : AddCircle L) + x.1,x.2)
def chart (x y : Event L V) : ℝ × V := (rep L (y.1 - x.1), y.2 - x.2)
def pt (x : Event L V) (v : ℝ × V) : Event L V := ((v.1 : AddCircle L) + x.1,v.2 + x.2)

theorem chart_pt (x : Event L V) : ∀ᶠ v in 𝓝 (0 : ℝ × V), chart L x (pt L x v) = v := by
  have hc : Tendsto (Prod.fst : ℝ × V → ℝ) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt
  filter_upwards [hc.eventually (lift_local L)] with v hv
  simp only [chart,pt,add_sub_cancel_right,hv]

theorem moving (t : ℝ) (x : Event L V) :
    (fun v => chart L (shift L t x) (shift L t (pt L x v))) =ᶠ[𝓝 (0:ℝ × V)] id := by
  filter_upwards [chart_pt L x] with v hv
  simp only [chart,pt,shift,add_sub_add_left_eq_sub,id_eq] at hv ⊢
  exact hv

theorem orbit_lift (x : Event L V) :
    (fun t => chart L x (shift L t x)) =ᶠ[𝓝 (0:ℝ)] fun t => (t,(0:V)) := by
  filter_upwards [lift_local L] with t ht
  simp only [chart,shift,add_sub_cancel_right,sub_self,ht]

variable [NormedSpace ℝ V]

def flow (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Flow (Event L V) (ℝ × V) where
  act := shift L
  zero x := by simp [shift,AddCircle.coe_zero]
  add t s x := by simp only [shift,AddCircle.coe_add,add_assoc]
  time x := ((AddCircle.continuous_mk' L).add continuous_const).prodMk continuous_const
  space t := (continuous_const.add continuous_fst).prodMk continuous_snd
  coord := chart L
  point := pt L
  center x := by simp [chart,rep_zero]
  at_zero x := by simp [pt,AddCircle.coe_zero]
  point_cont x := ((((AddCircle.continuous_mk' L).comp continuous_fst).add
    continuous_const).prodMk (continuous_snd.add continuous_const)).continuousAt
  left x := by
    filter_upwards with y
    simp only [pt,chart,lift_back,sub_add_cancel]
  right := chart_pt L
  spatial t x := differentiableAt_id.congr_of_eventuallyEq (moving L t x)
  temporal x := (differentiableAt_id.prodMk (differentiableAt_const (0:V))).congr_of_eventuallyEq
    (orbit_lift L x)

theorem derivative (x : Event L V) (t : ℝ) :
    (flow L V).push t x = ContinuousLinearMap.id ℝ (ℝ × V) :=
  (moving L t x).fderiv_eq.trans (hasFDerivAt_id (𝕜 := ℝ) (0:ℝ × V)).fderiv

theorem velocity (x : Event L V) : (flow L V).speed x = (1,0) :=
  ((orbit_lift L x).hasDerivAt_iff.mpr
    ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:V)))).deriv

theorem period (x : Event L V) : IsLeast ((flow L V).returns x) L := by
  have hp := hL.out
  constructor
  · refine ⟨hp,?_⟩
    change shift L L x = x
    simp [shift,AddCircle.coe_period]
  · rintro s ⟨hs,he⟩
    have ht : (s : AddCircle L) + x.1 = x.1 := congrArg Prod.fst he
    have hz : (s : AddCircle L) = 0 := add_right_cancel (ht.trans (zero_add _).symm)
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_of_pos_iff L hp hs).mp hz
    rw [nsmul_eq_mul] at hn
    have h1 : 1 ≤ n := by
      by_contra! h
      have : n = 0 := by omega
      simp [this] at hn
      linarith
    rw [← hn]
    exact le_mul_of_one_le_left hp.le (by exact_mod_cast h1)

section Minkowski
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
open scoped RealInnerProductSpace

def eta (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] : MetricForm (ℝ × W) :=
  (show W →L[ℝ] W →L[ℝ] ℝ from innerSL ℝ).bilinearComp (ContinuousLinearMap.snd ℝ ℝ W) (ContinuousLinearMap.snd ℝ ℝ W) -
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.fst ℝ ℝ W) (ContinuousLinearMap.fst ℝ ℝ W)

theorem eta_apply (v w : ℝ × W) : eta W v w = ⟪v.2,w.2⟫ - v.1*w.1 := rfl

theorem symmetric (v w : ℝ × W) : eta W v w = eta W w v := by
  rw [eta_apply,eta_apply,real_inner_comm,mul_comm]

theorem nondegenerate (v : ℝ × W) (h : ∀ w, eta W v w = 0) : v = 0 := by
  have h1 : v.1 = 0 := by simpa [eta_apply] using h (1,0)
  have h2 : v.2 = 0 := by
    have ht := h (0,v.2)
    simpa [eta_apply,inner_self_eq_zero] using ht
  exact Prod.ext h1 h2

theorem flat_killing : (flow L W).Killing (fun _ => eta W) := by
  apply (flow L W).killing_iff.mpr
  intro x t v w
  rw [derivative]; rfl

theorem flat_timelike (x : Event L W) :
    eta W ((flow L W).speed x) ((flow L W).speed x) = -1 := by
  simp [velocity,eta_apply]

theorem proper (x : Event L W) :
    (∫ t in (0:ℝ)..L, (flow L W).lapse (fun _ => eta W) ((flow L W).act t x)) = L ∧
    IsLeast ((flow L W).returns x) L ∧
    (∀ s, (flow L W).act s x = x ↔ ∃ n : ℤ, s = (n:ℝ)*L) := by
  have hi := ((flow L W).proper_period (flat_killing L)
    (show eta W ((flow L W).speed x) ((flow L W).speed x) < 0 by rw [flat_timelike]; norm_num)
    (period L x)).2.1
  exact ⟨by rw [hi]; simp [Flow.lapse,flat_timelike],period L x,(flow L W).all_periods (period L x)⟩
theorem regular (x : Event L W) : (flow L W).SmoothAt (fun _ => eta W) x := by
  have hu : ∀ᶠ z in 𝓝 (0:ℝ × W), (flow L W).changeAt x z =ᶠ[𝓝 z] fun y => y-z := by
    filter_upwards with z
    have hs : Tendsto (fun y : ℝ × W => y.1 - z.1) (𝓝 z) (𝓝 0) := by
      simpa only [ContinuousAt,sub_self] using
        ((continuous_fst.sub (continuous_const (y := z.1))).continuousAt (x := z))
    filter_upwards [hs.eventually (lift_local L)] with v hv
    change chart L (pt L x z) (pt L x v) = v-z
    simp only [chart,pt,add_sub_add_right_eq_sub,← AddCircle.coe_sub,hv]
    rfl
  have hv : (flow L W).metric (fun _ => eta W) x =ᶠ[𝓝 (0:ℝ × W)] fun _ => eta W := by
    filter_upwards [hu] with z hz
    have hj : (flow L W).jac x z = ContinuousLinearMap.id ℝ (ℝ × W) :=
      hz.fderiv_eq.trans ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const z).fderiv
    rw [Flow.metric,hj]; rfl
  refine ⟨?_,(differentiableAt_const (𝕜 := ℝ) (eta W)).congr_of_eventuallyEq hv,?_⟩
  · have he : (flow L W).fixed x =ᶠ[𝓝 ((0:ℝ),(0:ℝ × W))]
        (fun a : ℝ × ℝ × W => (a.1+a.2.1,a.2.2)) := by
      have hc : Tendsto (fun a : ℝ × ℝ × W => a.1+a.2.1) (𝓝 (0,0)) (𝓝 0) := by
        have h : Continuous (fun a : ℝ × ℝ × W => a.1+a.2.1) := by fun_prop
        simpa only [ContinuousAt,Prod.fst_zero,add_zero] using h.continuousAt (x := (0,0))
      filter_upwards [hc.eventually (lift_local L)] with a ha
      change chart L x (shift L a.1 (pt L x a.2)) = _
      simp only [chart,pt,shift,← add_assoc,add_sub_cancel_right,← AddCircle.coe_add,ha]
    have hc : ContDiff ℝ 2 (fun a : ℝ × ℝ × W => (a.1+a.2.1,a.2.2)) :=
      (contDiff_fst.add (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)
    exact hc.contDiffAt.congr_of_eventuallyEq he
  · filter_upwards [hu] with z hz
    exact (differentiableAt_id.sub_const z).congr_of_eventuallyEq hz

theorem pde : (flow L W).KillingPDE (fun _ => eta W) :=
  ((flow L W).from_PDE _ (regular L)).mpr (flat_killing L)

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Spacetime (L : ℝ) := Event L Space
end Minkowski
end Detector.Orbit.Cylinder

#print axioms Detector.Orbit.Cylinder.lift_back
#print axioms Detector.Orbit.Cylinder.lift_local
#print axioms Detector.Orbit.Cylinder.rep_zero
#print axioms Detector.Orbit.Cylinder.chart_pt
#print axioms Detector.Orbit.Cylinder.moving
#print axioms Detector.Orbit.Cylinder.orbit_lift
#print axioms Detector.Orbit.Cylinder.derivative
#print axioms Detector.Orbit.Cylinder.velocity
#print axioms Detector.Orbit.Cylinder.period
#print axioms Detector.Orbit.Cylinder.eta_apply
#print axioms Detector.Orbit.Cylinder.symmetric
#print axioms Detector.Orbit.Cylinder.nondegenerate
#print axioms Detector.Orbit.Cylinder.flat_killing
#print axioms Detector.Orbit.Cylinder.flat_timelike
#print axioms Detector.Orbit.Cylinder.proper
#print axioms Detector.Orbit.Cylinder.regular
#print axioms Detector.Orbit.Cylinder.pde
