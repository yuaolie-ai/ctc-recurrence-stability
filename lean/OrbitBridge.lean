import OrbitConnection
import OrbitSeam
import OrbitCylinder
import ReadingBridge
import PauliFlow

/-! Entry points from the geometric hypotheses to the analytical dichotomy.
No geometric hypothesis asserts unitarity or identifies a quantum lift. -/
open Filter Topology
noncomputable section
set_option maxHeartbeats 1000000
namespace Detector.Orbit
variable {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped ComplexInnerProductSpace
open Detector.General Detector.General.Affine Detector.General.AnalyticEndpoint Detector.Generator

namespace Flow
open Charts
variable (F : Flow M E) (g : M → MetricForm E)

def CovariantKilling : Prop :=
  ∀ x (Γ : E → E → E), (∀ u v, Γ u v = Γ v u) →
    (∀ u v w, fderiv ℝ (F.metric g x) 0 u v w =
      g x (Γ u v) w + g x v (Γ u w)) →
    ∀ v w, let X := field (F.fixed x)
           let nabla := fun u => fderiv ℝ X 0 u + Γ u (X 0)
           g x (nabla v) w + g x v (nabla w) = 0

theorem covariant_iff [FiniteDimensional ℝ E] (hs : ∀ x v w, g x v w = g x w v)
    (hn : ∀ x v, (∀ w, g x v w = 0) → v = 0) (hr : ∀ x, F.SmoothAt g x) :
    F.CovariantKilling g ↔ F.Killing g := by
  rw [← F.from_PDE g hr]
  constructor
  · intro h x v w
    obtain ⟨Γ,⟨hΓ,hg⟩,_⟩ := F.connection g hs hn x (hr x)
    rw [F.covariant g x Γ hΓ hg v w]
    exact h x Γ hΓ hg v w
  · intro h x Γ hΓ hg v w
    exact (F.covariant g x Γ hΓ hg v w).symm.trans (h x v w)

/-- The line element in moving charts, with no single coordinate chart
covering the closed orbit. -/
theorem paper_line (hk : F.Killing g) (x : M) (hx : g x (F.speed x) (F.speed x) < 0)
    (t h : ℝ) :
    let y := F.act t x
    let v := deriv (fun s => F.coord y (F.act s x)) t
    v = F.speed y ∧ (F.lapse g x * h)^2 = -g y (h • v) (h • v) ∧
    HasDerivAt (fun s => g (F.act s x) (F.speed (F.act s x)) (F.speed (F.act s x))) 0 t := by
  intro y v
  have he : v = F.speed y := (F.tangent x t).deriv
  refine ⟨he,?_,?_⟩
  · rw [he,mul_pow,lapse,Real.sq_sqrt (neg_pos.mpr hx).le]
    simp only [y,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,F.constant_norm hk]
    ring
  · have hu : (fun s => g (F.act s x) (F.speed (F.act s x)) (F.speed (F.act s x))) =
        fun _ : ℝ => g x (F.speed x) (F.speed x) := funext (F.constant_norm hk x)
    rw [hu]; exact hasDerivAt_const _ _

end Flow

namespace Seam
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The relation at the endpoint is derived by composition. Only agreement
at a half-turn, not recurrence at the endpoint, is assumed here. -/
theorem half_turn (T : ℝ) (V : AddCircle T → H ≃ₗᵢ[ℂ] H)
    (law : ∀ a b, ∃ z : ℂ, ∀ v, V a (V b v) = z • V (a+b) v)
    (G : ℝ → H ≃ₗᵢ[ℂ] H)
    (group : ∀ t s v, G (t+s) v = G t (G s v))
    (agree : ∃ z : ℂ, ∀ v, G (T/2) v = z • V ((T/2:ℝ) : AddCircle T) v) :
    Scalar (G T) := by
  obtain ⟨z,hz⟩ := agree
  obtain ⟨u,hu⟩ := law ((T/2:ℝ) : AddCircle T) ((T/2:ℝ) : AddCircle T)
  obtain ⟨w,hw⟩ := projective_identity V law
  have hT (v : H) : G T v = G (T/2) (G (T/2) v) := by
    rw [← group,add_halves]
  refine ⟨z*(z*(u*w)),fun v => ?_⟩
  rw [hT,hz,hz,map_smul,hu,← AddCircle.coe_add,add_halves,AddCircle.coe_period,hw]
  simp only [smul_smul]

theorem phase_modulus (U : H ≃ₗᵢ[ℂ] H) (a : H) (ha : ‖a‖ = 1)
    (z : ℂ) (hz : U a = z • a) : ‖z‖ = 1 := by
  have hn := congrArg norm hz
  rwa [U.norm_map,norm_smul,ha,mul_one,eq_comm] at hn

omit [TopologicalSpace M] in
/-- Deduce the seam in coordinates from a fixed quantum bundle over M. -/
theorem fibre_law (B : M → Type*) [∀ z, NormedAddCommGroup (B z)]
    [∀ z, InnerProductSpace ℂ (B z)] {x y : M} (h : y = x)
    (A : H ≃ₗᵢ[ℂ] B x) (C : H ≃ₗᵢ[ℂ] B y) :
    ∃! S : H ≃ₗᵢ[ℂ] H, ∀ v, A (S v) = same B h (C v) :=
  unique A (C.trans (same B h))

/-- Coordinate readout agrees with the observable in the common physical fibre. -/
theorem observable (A : H ≃ₗᵢ[ℂ] K) (B : H ≃ₗᵢ[ℂ] K) (U : H ≃ₗᵢ[ℂ] H)
    (D : K →L[ℂ] K) (a : H) :
    ⟪join A B U a,A.symm (D (A (join A B U a)))⟫ = ⟪B (U a),D (B (U a))⟫ := by
  rw [← A.inner_map_map, A.apply_symm_apply]
  simp only [join,compare,LinearIsometryEquiv.trans_apply,A.apply_symm_apply]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The physical data enter only after the existence and value of the
proper period have been proved. This uses the original bounded-family theorem. -/
theorem geometry_to_dichotomy [T1Space M] [FiniteDimensional ℝ E] [CompleteSpace H]
    (F : Flow M E) (g : M → MetricForm E)
    (hs : ∀ x v w, g x v w = g x w v)
    (hn : ∀ x v, (∀ w, g x v w = 0) → v = 0)
    (hr : ∀ x, F.SmoothAt g x) (hk : F.CovariantKilling g)
    (x : M) (ht : g x (F.speed x) (F.speed x) < 0)
    (hp : (F.returns x).Nonempty)
    (A B : H ≃ₗᵢ[ℂ] K)
    {D : H → H → Prop} {G : ℝ → H ≃ₗᵢ[ℂ] H}
    (hG : Autonomous D G) (J : P →L[ℝ] (H →L[ℂ] H))
    (sa : ∀ p a b, ⟪a,J p b⟫ = ⟪J p a,b⟫) :
    ∃ L T, F.act L x = x ∧ IsLeast (F.returns x) L ∧
      T = (∫ t in (0:ℝ)..L, F.lapse g (F.act t x)) ∧ T = L * F.lapse g x ∧ 0 < T ∧
      IsLeast {τ : ℝ | 0 < τ ∧ F.act (τ / F.lapse g x) x = x} T ∧
      (∀ v, A (compare A B v) = B v) ∧
      let U := fun p => join A B (dynamics hG J sa p T)
      ((∀ p, AllReturns U p) ∨
        (IsClosed {p | AllReturns U p} ∧ interior {p | AllReturns U p} = ∅ ∧
          ∃ a : H, ‖a‖ = 1 ∧ IsOpen {p | ¬ RayReturns U a p} ∧ Dense {p | ¬ RayReturns U a p})) := by
  obtain ⟨L,hL,_,hi,hT,hm⟩ := F.clock ((F.covariant_iff g hs hn hr).mp hk) ht hp
  refine ⟨L,L * F.lapse g x,hL.1.2,hL,hi.symm,rfl,hT,hm,fun v => A.apply_symm_apply _,?_⟩
  exact (bounded_family hG J sa (compare A B) (L * F.lapse g x)).2.2.2
end Seam

namespace Comparison
open Detector.Pauli Detector.Orbit.Seam

theorem nonscalar (T : ℝ) (ht : 0 < T) : ¬Scalar (Pauli.flow T 1 1 T) := by
  intro h
  obtain ⟨n,hn⟩ := (Pauli.orbit ht 1 1).mp h
  have he := Real.sq_sqrt (show (0:ℝ) ≤ 1^2 + 1^2 by norm_num)
  rw [hn] at he
  rcases le_or_gt n 1 with h1|h1
  · have hh : (n:ℝ) ≤ 1 := by exact_mod_cast h1
    nlinarith [(show 0 ≤ (n:ℝ) by positivity)]
  · have hh : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    nlinarith

/-- Same actual flat geometry, same proper period, same identity
comparison. Two autonomous groups disagree about recurrence. -/
theorem same_geometry (T : ℝ) [ht : Fact (0 < T)] (x : Cylinder.Spacetime T) :
    let F := Cylinder.flow T Cylinder.Space
    let g := fun _ : Cylinder.Spacetime T => Cylinder.eta Cylinder.Space
    F.CovariantKilling g ∧ IsLeast (F.returns x) T ∧
    ((∫ s in (0:ℝ)..T, F.lapse g (F.act s x)) = T) ∧
    F.push T x = ContinuousLinearMap.id ℝ _ ∧
    Autonomous (fun _ y => y = 0) vacuumFlow ∧ Scalar (vacuumFlow T) ∧
    (∃ D, Autonomous D (Pauli.flow T 1 1)) ∧ ¬Scalar (Pauli.flow T 1 1 T) := by
  intro F g
  have h := Cylinder.proper T x
  have hg := (F.covariant_iff g (fun _ => Cylinder.symmetric)
    (fun _ => Cylinder.nondegenerate) (Cylinder.regular T)).mpr (Cylinder.flat_killing T)
  exact ⟨hg,h.2.1,h.1,Cylinder.derivative T x T,stationary,⟨1,fun a => (one_smul ℂ a).symm⟩,
    ⟨_,flow_graph T 1 1⟩,nonscalar T ht.out⟩
end Comparison
end Detector.Orbit

#print axioms Detector.Orbit.Flow.covariant_iff
#print axioms Detector.Orbit.Flow.paper_line
#print axioms Detector.Orbit.Seam.half_turn
#print axioms Detector.Orbit.Seam.phase_modulus
#print axioms Detector.Orbit.Seam.fibre_law
#print axioms Detector.Orbit.Seam.observable
#print axioms Detector.Orbit.Seam.geometry_to_dichotomy
#print axioms Detector.Orbit.Comparison.nonscalar
#print axioms Detector.Orbit.Comparison.same_geometry
