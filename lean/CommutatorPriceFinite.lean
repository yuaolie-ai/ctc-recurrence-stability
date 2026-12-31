import PhaseTolerance
import ScalarCriterion

/-! An exact residual of zero is equivalent to commutation. The finite
commutator estimate uses the stronger norm bound for a difference of
two states with pure reference. -/
open scoped ComplexInnerProductSpace ENNReal
open Detector.Return Detector.General
noncomputable section
namespace Detector.Tolerance
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {x : H} {U : H ≃ₗᵢ[ℂ] H} {A C σ : H →L[ℂ] H}
set_option maxHeartbeats 1000000

/-- An extended-real cost implements the convention inf ∅ = +∞. -/
def extendedCost (x : H) (U : H ≃ₗᵢ[ℂ] H) (ε : ℝ) : ℝ≥0∞ :=
  sInf (ENNReal.ofReal '' admissibleCosts x U ε)

def bracket (C P : H →L[ℂ] H) := C.comp P - P.comp C

theorem bracket_nonzero (hc : ¬ ∃ z : ℂ, ∀ x, C x = z • x) :
    ∃ x : H, ‖x‖ = 1 ∧ bracket C (rankOne x) ≠ 0 := by
  obtain ⟨x,y,hx,_,ho,he⟩ := (nonscalar_iff C).mp hc
  refine ⟨x,hx,?_⟩
  intro hz
  have h := DFunLike.congr_fun hz x
  change C (⟪x,x⟫ • x) - ⟪x,C x⟫ • x = 0 at h
  rw [inner_self_eq_norm_sq_to_K,hx,RCLike.ofReal_one,one_pow,one_smul] at h
  exact he (by rw [sub_eq_zero.mp h,inner_smul_right,ho,mul_zero])

theorem bracket_bound (C P : H →L[ℂ] H) :
    ‖bracket C P‖ ≤ 2*‖C‖*‖P‖ := by
  apply (norm_sub_le (C.comp P) (P.comp C)).trans
  linarith only [C.opNorm_comp_le P,P.opNorm_comp_le C]

variable [CompleteSpace H]
theorem trace_zero (ht : TraceClass A) (hz : singularNorm A ≤ 0) : A = 0 := by
  obtain ⟨r,hr⟩ := ht
  rw [singularNorm_eq hr] at hz
  obtain ⟨S,e,s,he,hs⟩ := hr
  have h (i) : A (e i) = 0 := by
    apply norm_le_zero_iff.mp
    rw [he.size i]
    exact (hs.summable.le_tsum i (fun j _ => he.nonneg j)).trans (hs.tsum_eq.le.trans hz)
  apply ContinuousLinearMap.ext
  intro v
  apply (A.hasSum (e.hasSum_repr v)).unique
  simp [Function.comp_def,h]
  exact hasSum_zero

theorem zero_residual_iff (hσ : NormalState σ) :
    residual U σ ≤ 0 ↔ ∀ v, U (σ v) = σ (U v) := by
  constructor
  · intro hr
    have hz : singularNorm (evolve U σ - σ) ≤ 0 := by unfold residual at hr; linarith
    have h := sub_eq_zero.mp (trace_zero (mixed_difference (normal_evolve U hσ) hσ) hz)
    intro v
    have hh := DFunLike.congr_fun h (U v)
    rwa [evolve_apply,U.symm_apply_apply] at hh
  · intro h
    have he : evolve U σ = σ := by
      apply ContinuousLinearMap.ext
      intro v
      rw [evolve_apply,h,U.apply_symm_apply]
    obtain ⟨_,e,_⟩ := exists_hilbertBasis ℂ H
    unfold residual
    rw [← (trace_duality e (mixed_difference (normal_evolve U hσ) hσ)).2.2.1,he,sub_self]
    apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
    apply csSup_le (show (dualValues e 0).Nonempty from ⟨_,0,by simp,rfl⟩)
    rintro _ ⟨B,_,rfl⟩
    simp

theorem finite_bracket (hx : ‖x‖ = 1) (hs : NormalState σ)
    (hcomm : ∀ v, C (σ v) = σ (C v)) :
    ‖bracket C (rankOne x)‖ ≤ 2*‖C‖*(singularNorm (rankOne x - σ)/2) := by
  have h : bracket C (rankOne x) = bracket C (rankOne x - σ) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [bracket,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
      map_sub,hcomm,sub_sub_sub_cancel_right]
  rw [h,singular_distance hx hs,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact (bracket_bound _ _).trans (mul_le_mul_of_nonneg_left (pure_op_le_distance hx hs)
    (by positivity))

theorem finite_cost (hx : ‖x‖ = 1) (hc : C ≠ 0)
    (hcomm : ∀ σ : H →L[ℂ] H, (∀ v, U (σ v) = σ (U v)) → ∀ v, C (σ v) = σ (C v)) :
    ENNReal.ofReal (‖bracket C (rankOne x)‖ / (2*‖C‖)) ≤ extendedCost x U 0 := by
  apply le_sInf
  rintro _ ⟨_,⟨σ,hσ,hr,rfl⟩,rfl⟩
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (mul_pos (by norm_num) (norm_pos_iff.mpr hc)),mul_comm]
  exact finite_bracket hx hσ (hcomm σ ((zero_residual_iff hσ).mp hr))

#print axioms bracket_nonzero
#print axioms bracket_bound
#print axioms trace_zero
#print axioms zero_residual_iff
#print axioms finite_bracket
#print axioms finite_cost
end Detector.Tolerance
