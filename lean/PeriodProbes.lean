import PeriodCovariance
/-! A concrete separating family of bounded observables. For a unit b these
are rank-one tests rotated back to the chosen angular origin. -/
open Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Periods
open Detector.Orbit Detector.Orbit.Seam Detector.Generator

namespace Axial
open Real
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D B : H → H → Prop} {G V : ℝ → H ≃ₗᵢ[ℂ] H}

def test (V : ℝ → H ≃ₗᵢ[ℂ] H) (b : H) (s : ℝ) : H →L[ℂ] H :=
  let a := (V s).symm b
  (innerSL ℂ a).smulRight a

theorem test_action (b x : H) (s : ℝ) :
    V s (test V b s x) = ⟪b,V s x⟫ • b := by
  change V s (⟪(V s).symm b,x⟫ • (V s).symm b) = _
  rw [map_smul,← (V s).inner_map_map ((V s).symm b) x,
      LinearIsometryEquiv.apply_symm_apply]

theorem test_zero (v : Autonomous B V) (b x : H) :
    test V b 0 x = ⟪b,x⟫ • b := by
  have h := test_action (V := V) b x 0
  rwa [v.zero,v.zero] at h

theorem test_separates (v : Autonomous B V) : Separates (test V) := by
  intro x y _ _ h b _
  have e (w : H) : ⟪w,test V b 0 w⟫ = ((‖⟪b,w⟫‖^2 : ℝ) : ℂ) := by
    rw [test_zero v,inner_smul_right,← inner_conj_symm w b,Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  exact Complex.ofReal_injective (by rw [← e,← e,h])

theorem test_covariant (v : Autonomous B V) : Covariant (test V) V := by
  intro b φ s x
  apply (V (φ+s)).injective
  rw [test_action,v.add,v.add,LinearIsometryEquiv.apply_symm_apply,test_action]

theorem test_observed (v : Autonomous B V) : Observed (test V) V 1 := by
  intro t b x _
  rw [one_mul,expectation (test_covariant v)]

theorem test_period (v : Autonomous B V) (a : H) (ha : ‖a‖ = 1) :
    (∀ b, test V b (2*π) = test V b 0) ↔ Scalar (V (2*π)) := by
  refine ⟨rotation a ha (test_separates v) (test_covariant v),?_⟩
  rintro ⟨z,hz⟩ b
  ext x
  apply (V (2*π)).injective
  rw [test_action,hz,inner_smul_right,test_zero v,hz,smul_smul]

theorem insufficient (G V : ℝ → H ≃ₗᵢ[ℂ] H) (k : ℝ) :
    ∃ O : Unit → ℝ → H →L[ℂ] H, Covariant O V ∧
      (∀ i, O i (2*π) = O i 0) ∧ Observed O G k := by
  refine ⟨fun _ _ => ContinuousLinearMap.id ℂ H,?_,fun _ => rfl,?_⟩
  · intro i φ b x; simp
  · intro t i x _; simp

end Axial
end Detector.Periods

#print axioms Detector.Periods.Axial.test_action
#print axioms Detector.Periods.Axial.test_zero
#print axioms Detector.Periods.Axial.test_separates
#print axioms Detector.Periods.Axial.test_covariant
#print axioms Detector.Periods.Axial.test_observed
#print axioms Detector.Periods.Axial.test_period
#print axioms Detector.Periods.Axial.insufficient
