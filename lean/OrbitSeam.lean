import OrbitPeriod
import BoundedFamily
import Mathlib.Topology.Instances.AddCircle

/-! The tangent return map, the tautological identification of a fibre at
equal events, and unitary comparison in chosen endpoint frames. -/
open Filter Topology
noncomputable section
set_option maxHeartbeats 1200000
namespace Detector.Orbit
namespace Flow
variable {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (F : Flow M E) {g : M → MetricForm E} {x : M} {L : ℝ}

/-- A period at a point gives a little-group element fixing the tangent. -/
theorem isotropy (hk : F.Killing g) (hx : F.act L x = x) :
    F.push L x (F.speed x) = F.speed x ∧
    (∀ v w, g x (F.push L x v) (F.push L x w) = g x v w) ∧
    (∀ v, F.push (-L) x (F.push L x v) = v) ∧
    (∀ v, g x (F.speed x) v = 0 → g x (F.speed x) (F.push L x v) = 0) := by
  have ht := F.push_generator L x
  have hi := F.isometry hk x L
  have hb := F.push_inverse L x
  rw [hx] at ht hi hb
  refine ⟨ht,hi,hb,?_⟩
  intro v hv
  simpa only [ht,hv] using hi (F.speed x) v

theorem full_period (h : ∀ y, F.act L y = y) (x : M) :
    F.push L x = ContinuousLinearMap.id ℝ E := by
  have he : F.localMap L x = F.localMap 0 x := by
    funext v; simp only [localMap,h,F.zero]
  unfold push
  rw [he]
  exact F.push_zero x

theorem global_to_orbit (L : ℝ) (hL : 0 < L) (h : ∀ y, F.act L y = y) (x : M) :
    (F.returns x).Nonempty := ⟨L,hL,h x⟩
end Flow
namespace Seam
variable {M : Type*} {x y : M}

/-- A fixed bundle over spacetime. An equality of base points gives
transport by equality, irrespective of any connection used en route. -/
def same (B : M → Type*) [∀ z, NormedAddCommGroup (B z)] [∀ z, InnerProductSpace ℂ (B z)]
    (h : y = x) : B y ≃ₗᵢ[ℂ] B x := by
  subst y
  exact LinearIsometryEquiv.refl ℂ _

theorem same_loop (B : M → Type*) [∀ z, NormedAddCommGroup (B z)]
    [∀ z, InnerProductSpace ℂ (B z)] (h : x = x) (v : B x) :
    same B h v = v := rfl

variable {H J K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- A and B send initial and final coordinates to the same physical fibre. -/
def compare (A : H ≃ₗᵢ[ℂ] K) (B : J ≃ₗᵢ[ℂ] K) : J ≃ₗᵢ[ℂ] H := B.trans A.symm

theorem unique (A : H ≃ₗᵢ[ℂ] K) (B : J ≃ₗᵢ[ℂ] K) :
    ∃! S : J ≃ₗᵢ[ℂ] H, ∀ v, A (S v) = B v := by
  refine ⟨compare A B,fun v => A.apply_symm_apply _,?_⟩
  intro S h
  ext v
  exact A.injective ((h v).trans (A.apply_symm_apply _).symm)

def join (A : H ≃ₗᵢ[ℂ] K) (B : J ≃ₗᵢ[ℂ] K) (U : H ≃ₗᵢ[ℂ] J) :=
  U.trans (compare A B)

theorem ray (A : H ≃ₗᵢ[ℂ] K) (B : J ≃ₗᵢ[ℂ] K) (U : H ≃ₗᵢ[ℂ] J) (a : H) (z : ℂ) :
    join A B U a = z • a ↔ B (U a) = z • A a := by
  rw [← A.injective.eq_iff]
  simp only [join,compare,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply,map_smul]

theorem frame_change (A : H ≃ₗᵢ[ℂ] K) (B : J ≃ₗᵢ[ℂ] K) (U : H ≃ₗᵢ[ℂ] J)
    (R : H ≃ₗᵢ[ℂ] H) (Q : J ≃ₗᵢ[ℂ] J) (v : H) :
    join (R.trans A) (Q.trans B) ((R.trans U).trans Q.symm) v =
      R.symm (join A B U (R v)) := by
  change R.symm (A.symm (B (Q (Q.symm (U (R v)))))) = _
  rw [Q.apply_symm_apply]; rfl

def Scalar (U : H ≃ₗᵢ[ℂ] H) := ∃ z : ℂ, ∀ v, U v = z • v

theorem invariant (A : H ≃ₗᵢ[ℂ] K) (B : J ≃ₗᵢ[ℂ] K) (U : H ≃ₗᵢ[ℂ] J)
    (R : H ≃ₗᵢ[ℂ] H) (Q : J ≃ₗᵢ[ℂ] J) :
    Scalar (join (R.trans A) (Q.trans B) ((R.trans U).trans Q.symm)) ↔
    Scalar (join A B U) := by
  constructor
  · rintro ⟨z,h⟩
    refine ⟨z,fun v => ?_⟩
    have hh := congrArg R (h (R.symm v))
    simpa only [frame_change,R.apply_symm_apply,map_smul] using hh
  · rintro ⟨z,h⟩
    exact ⟨z, fun v => by rw [frame_change,h,map_smul,R.symm_apply_apply]⟩

theorem any_comparison (A : H ≃ₗᵢ[ℂ] K) (S : J ≃ₗᵢ[ℂ] H) :
    ∃ B : J ≃ₗᵢ[ℂ] K, compare A B = S := by
  refine ⟨S.trans A,?_⟩
  ext v
  exact A.symm_apply_apply _

/-- Allowing arbitrary recalibration for each parameter can trivialize any family. -/
theorem recalibrate {P : Type*} (U : P → H ≃ₗᵢ[ℂ] J) :
    ∃ S : P → J ≃ₗᵢ[ℂ] H, ∀ p v, S p (U p v) = v :=
  ⟨fun p => (U p).symm,fun p v => (U p).symm_apply_apply v⟩

theorem fixed_criterion (S : J ≃ₗᵢ[ℂ] H) (U : H ≃ₗᵢ[ℂ] J) :
    Scalar (U.trans S) ↔ ∃ z : ℂ, ∀ v, U v = z • S.symm v := by
  constructor
  · rintro ⟨z,h⟩
    refine ⟨z,fun v => S.injective ?_⟩
    simpa only [map_smul,S.apply_symm_apply] using h v
  · rintro ⟨z,h⟩
    exact ⟨z,fun v => by rw [LinearIsometryEquiv.trans_apply,h,map_smul,S.apply_symm_apply]⟩

/-- A normalized lift of a projective action of the period group
has a scalar endpoint whenever the compared dynamics represents its class. -/
theorem descends (T : ℝ) (V : AddCircle T → H ≃ₗᵢ[ℂ] H)
    (h0 : Scalar (V 0)) (S : J ≃ₗᵢ[ℂ] H) (U : H ≃ₗᵢ[ℂ] J)
    (h : ∃ z : ℂ, ∀ v, S (U v) = z • V (T : AddCircle T) v) :
    Scalar (U.trans S) := by
  obtain ⟨w,hw⟩ := h0
  obtain ⟨z,hz⟩ := h
  refine ⟨z*w,fun v => ?_⟩
  rw [LinearIsometryEquiv.trans_apply,hz,AddCircle.coe_period,hw,smul_smul]

theorem projective_identity {G : Type*} [AddMonoid G] (V : G → H ≃ₗᵢ[ℂ] H)
    (law : ∀ a b, ∃ z : ℂ, ∀ v, V a (V b v) = z • V (a+b) v) : Scalar (V 0) := by
  obtain ⟨z,hz⟩ := law 0 0
  refine ⟨z,fun v => ?_⟩
  simpa only [zero_add,LinearIsometryEquiv.apply_symm_apply] using hz ((V 0).symm v)

theorem projective_return (T : ℝ) (V : AddCircle T → H ≃ₗᵢ[ℂ] H)
    (law : ∀ a b, ∃ z : ℂ, ∀ v, V a (V b v) = z • V (a+b) v)
    (S : J ≃ₗᵢ[ℂ] H) (U : H ≃ₗᵢ[ℂ] J)
    (h : ∃ z : ℂ, ∀ v, S (U v) = z • V (T : AddCircle T) v) :
    Scalar (U.trans S) :=
  descends T V (projective_identity V law) S U h

end Seam
end Detector.Orbit

#print axioms Detector.Orbit.Flow.isotropy
#print axioms Detector.Orbit.Flow.full_period
#print axioms Detector.Orbit.Flow.global_to_orbit
#print axioms Detector.Orbit.Seam.same_loop
#print axioms Detector.Orbit.Seam.unique
#print axioms Detector.Orbit.Seam.ray
#print axioms Detector.Orbit.Seam.frame_change
#print axioms Detector.Orbit.Seam.invariant
#print axioms Detector.Orbit.Seam.any_comparison
#print axioms Detector.Orbit.Seam.recalibrate
#print axioms Detector.Orbit.Seam.fixed_criterion
#print axioms Detector.Orbit.Seam.descends
#print axioms Detector.Orbit.Seam.projective_identity
#print axioms Detector.Orbit.Seam.projective_return
