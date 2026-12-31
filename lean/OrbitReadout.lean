import OrbitBridge
/-! If a complete set of transition probabilities calibrates the endpoints,
only a common phase remains free. A simultaneous frame change cannot change
recurrence. -/
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1300000
namespace Detector.Orbit.Seam
variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]

def Calibrated (S R : J ≃ₗᵢ[ℂ] H) : Prop :=
  ∀ a b, ‖a‖ = 1 → ‖b‖ = 1 → ‖⟪b,S a⟫‖^2 = ‖⟪b,R a⟫‖^2

theorem up_to_phase (S R : J ≃ₗᵢ[ℂ] H) (a₀ : J) (ha₀ : ‖a₀‖ = 1) :
    Calibrated S R ↔ ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ v, S v = z • R v := by
  constructor
  · intro hc
    let W := S.trans R.symm
    have h : Scalar W := by
      by_contra hn
      obtain ⟨a,b,ha,hb,ho,ht⟩ :=
        (Detector.General.nonscalar_iff (W : J →L[ℂ] J)).mp hn
      have he := hc a (R b) ha (by rw [R.norm_map,hb])
      rw [R.inner_map_map,ho,norm_zero] at he
      apply ht
      change ⟪b,R.symm (S a)⟫ = 0
      rw [← R.inner_map_map,R.apply_symm_apply]
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (⟪R b,S a⟫)])
    obtain ⟨z,hz⟩ := h
    refine ⟨z,phase_modulus W a₀ ha₀ z (hz a₀),fun v => ?_⟩
    have hu := congrArg R (hz v)
    simpa only [W,LinearIsometryEquiv.trans_apply,map_smul,R.apply_symm_apply] using hu
  · rintro ⟨z,hz,h⟩ a b _ _
    rw [h,inner_smul_right,norm_mul,hz,one_mul]

theorem symm (S R : J ≃ₗᵢ[ℂ] H) (hc : Calibrated S R) : Calibrated R S :=
  fun a b ha hb => (hc a b ha hb).symm

theorem scalar_independent (S R : J ≃ₗᵢ[ℂ] H) (a₀ : J) (ha₀ : ‖a₀‖ = 1)
    (hc : Calibrated S R) (U : H ≃ₗᵢ[ℂ] J) :
    Scalar (U.trans S) ↔ Scalar (U.trans R) := by
  have imp (A B : J ≃ₗᵢ[ℂ] H) (h : Calibrated A B) (hr : Scalar (U.trans B)) :
      Scalar (U.trans A) := by
    obtain ⟨z,_,hz⟩ := (up_to_phase A B a₀ ha₀).mp h
    obtain ⟨w,hw⟩ := hr
    exact ⟨z*w,fun v => by rw [LinearIsometryEquiv.trans_apply,hz,
      show B (U v) = w • v from hw v,smul_smul]⟩
  exact ⟨imp R S (symm S R hc),imp S R hc⟩

theorem density_independent (S R : J ≃ₗᵢ[ℂ] H) (a₀ : J) (ha₀ : ‖a₀‖ = 1)
    (hc : Calibrated S R) (U : H ≃ₗᵢ[ℂ] J) (ρ : H →L[ℂ] H) :
    (∀ x, S (U (ρ x)) = ρ (S (U x))) ↔ (∀ x, R (U (ρ x)) = ρ (R (U x))) := by
  obtain ⟨z,hz,h⟩ := (up_to_phase S R a₀ ha₀).mp hc
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  apply forall_congr'
  intro x
  rw [h,h,map_smul,smul_right_inj hn]

/-- Local comparisons alone have no implicit information about transport.
For any fixed nonzero proper time, the same raw dynamics can be combined
with two different physical gluing laws. These are not coordinate changes. -/
theorem distinct_gluings (T : ℝ) (ht : 0 < T) (U : H ≃ₗᵢ[ℂ] Detector.Pauli.Two) :
    ∃ S R : H ≃ₗᵢ[ℂ] Detector.Pauli.Two,
      Scalar (U.symm.trans S) ∧ ¬Scalar (U.symm.trans R) := by
  refine ⟨U,U.trans (Detector.Pauli.flow T 1 1 T),⟨1,?_⟩,?_⟩
  · intro v
    rw [LinearIsometryEquiv.trans_apply,U.apply_symm_apply,one_smul]
  · rintro ⟨z,hz⟩
    apply Comparison.nonscalar T ht
    exact ⟨z,fun v => by
      simpa only [LinearIsometryEquiv.trans_apply,U.apply_symm_apply] using hz v⟩
end Detector.Orbit.Seam

#print axioms Detector.Orbit.Seam.up_to_phase
#print axioms Detector.Orbit.Seam.symm
#print axioms Detector.Orbit.Seam.scalar_independent
#print axioms Detector.Orbit.Seam.density_independent
#print axioms Detector.Orbit.Seam.distinct_gluings
