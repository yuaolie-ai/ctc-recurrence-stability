import CostAttainFock

/-! Phase atoms are orthogonal projections onto full eigenspaces of
the endpoint. An eigenphase contributes just one direction, even in the
presence of multiplicities or energy aliasing. -/

open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 170000
namespace Detector.Marginal
open Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U V : H ≃ₗᵢ[ℂ] H} {ψ : H}


def eigPart (U : H ≃ₗᵢ[ℂ] H) (ψ : H) (z : ℂ) : H := by
  let A := (U : H →L[ℂ] H) - z • ContinuousLinearMap.id ℂ H
  let M := LinearMap.ker A
  letI : CompleteSpace M := (ContinuousLinearMap.isClosed_ker A).completeSpace_coe
  exact (M.orthogonalProjection ψ : H)

theorem eigPart_spec (U : H ≃ₗᵢ[ℂ] H) (ψ : H) (z : ℂ) :
    U (eigPart U ψ z) = z • eigPart U ψ z ∧
    ∀ x, U x = z • x → ⟪x,ψ⟫ = ⟪x,eigPart U ψ z⟫ := by
  let A := (U : H →L[ℂ] H) - z • ContinuousLinearMap.id ℂ H
  let M := LinearMap.ker A
  letI : CompleteSpace M := (ContinuousLinearMap.isClosed_ker A).completeSpace_coe
  constructor
  · exact sub_eq_zero.mp (show A (M.orthogonalProjection ψ : H) = 0 from
      (M.orthogonalProjection ψ).property)
  intro x hx
  have hm : x ∈ M := show A x = 0 from sub_eq_zero.mpr hx
  exact (M.inner_orthogonalProjection_eq_of_mem_left ⟨x,hm⟩ ψ).symm

def atom (U : H ≃ₗᵢ[ℂ] H) (ψ : H) (z : ℂ) := ‖eigPart U ψ z‖

def axis (U : H ≃ₗᵢ[ℂ] H) (ψ : H) (z : ℂ) : H :=
  (atom U ψ z : ℂ)⁻¹ • eigPart U ψ z

theorem atom_detect {x : H} {z : ℂ} (hx : U x = z • x) (he : ⟪x,ψ⟫ ≠ 0) :
    0 < atom U ψ z := by
  apply norm_pos_iff.mpr
  intro h
  apply he
  rw [(eigPart_spec U ψ z).2 x hx,h,inner_zero_right]

theorem axis_spec (U : H ≃ₗᵢ[ℂ] H) (ψ : H) (z : ℂ) :
    U (axis U ψ z) = z • axis U ψ z ∧
    (0 < atom U ψ z → ‖axis U ψ z‖ = 1) ∧
    ∀ x, U x = z • x → ⟪x,ψ⟫ = (atom U ψ z:ℂ) * ⟪x,axis U ψ z⟫ := by
  obtain ⟨he,hf⟩ := eigPart_spec U ψ z
  refine ⟨by rw [axis,map_smul,he,smul_comm],?_,?_⟩
  · intro h
    rw [axis,norm_smul,norm_inv,atom,Complex.norm_real,norm_norm]
    exact inv_mul_cancel₀ h.ne'
  intro x hx
  rw [hf x hx,axis,inner_smul_right,← mul_assoc]
  by_cases h : eigPart U ψ z = 0
  · simp [h]
  rw [atom,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)),one_mul]

theorem axis_pair (U : H ≃ₗᵢ[ℂ] H) (ψ : H) (z : ℂ) :
    ⟪ψ,axis U ψ z⟫ = (atom U ψ z:ℂ) := by
  obtain ⟨he,hn,hf⟩ := axis_spec U ψ z
  by_cases h : eigPart U ψ z = 0
  · simp [axis,atom,h]
  have ha : 0 < atom U ψ z := norm_pos_iff.mpr h
  rw [← inner_conj_symm,hf _ he,inner_self_eq_norm_sq_to_K,hn ha]
  simp

omit [CompleteSpace H] in
theorem phase_orth {x y : H} {z w : ℂ} (hx : U x = z • x) (hy : U y = w • y)
    (h : z ≠ w) : ⟪x,y⟫ = 0 := by
  by_cases h0 : x = 0
  · simp [h0]
  have hz : starRingEnd ℂ z * z = 1 := by
    have he := U.inner_map_map x x
    rw [hx,inner_smul_left,inner_smul_right,← mul_assoc] at he
    exact mul_right_cancel₀ (mt (inner_self_eq_zero (𝕜 := ℂ)).mp h0) (he.trans (one_mul _).symm)
  have he := U.inner_map_map x y
  rw [hx,hy,inner_smul_left,inner_smul_right,← mul_assoc] at he
  by_contra hne
  have hw := mul_right_cancel₀ hne (he.trans (one_mul _).symm)
  exact h (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hz) (hz.trans hw.symm))

#print axioms eigPart_spec
#print axioms atom_detect
#print axioms axis_spec
#print axioms axis_pair
#print axioms phase_orth
end Detector.Marginal
