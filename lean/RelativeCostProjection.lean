import PhaseToleranceState

/-! Exact operator distance of two rank-one projections, and its
consequence for a normal state. No dimension or overlap restriction. -/
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
namespace Detector.Marginal
open Detector.Return Detector.Resonant
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {x y a b ψ : H} {σ : H →L[ℂ] H}
set_option maxHeartbeats 1000000

private theorem square_on (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (rankOne x - rankOne y) ((rankOne x - rankOne y) x) =
      ((1 - ‖⟪x,y⟫‖^2:ℝ):ℂ) • x := by
  have h : ⟪y,x⟫ * ⟪x,y⟫ = ((‖⟪x,y⟫‖^2:ℝ):ℂ) := by
    rw [mul_comm,← inner_conj_symm y x,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp only [ContinuousLinearMap.sub_apply,rankOne,ContinuousLinearMap.smulRight_apply,
    innerSL_apply,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hx,hy,
    RCLike.ofReal_one,one_pow,one_smul,mul_one,h,sub_self,zero_smul,sub_zero]
  rw [Complex.ofReal_sub,Complex.ofReal_one]

/-- Apply the identity D³ = d² D, with D the difference of projections. -/
theorem projection_distance (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖rankOne x - rankOne y‖ = Real.sqrt (1 - ‖⟪x,y⟫‖^2) := by
  let D := rankOne x - rankOne y
  let d := 1 - ‖⟪x,y⟫‖^2
  have hx' : D (D x) = (d:ℂ) • x := square_on hx hy
  have hy' : D (D y) = (d:ℂ) • y := by
    have h := square_on hy hx
    rw [← neg_sub,norm_inner_symm (𝕜 := ℂ) y x,ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.neg_apply,map_neg,neg_neg] at h
    exact h
  have hsym (u v : H) : ⟪D u,v⟫ = ⟪u,D v⟫ := by
    simp only [D,ContinuousLinearMap.sub_apply,inner_sub_left,inner_sub_right,
      (normal_pure hx).1,(normal_pure hy).1]
  have h3 (v : H) : D (D (D v)) = (d:ℂ) • D v := by
    have h : D v = ⟪x,v⟫ • x - ⟪y,v⟫ • y := rfl
    rw [h,map_sub,map_smul,map_smul,map_sub,map_smul,map_smul,hx',hy']
    module
  have hsq (v : H) (he : D (D v) = (d:ℂ) • v) :
      ‖D v‖^2 = d * ‖v‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),hsym,he,inner_smul_right]
    change ((d:ℂ) * ⟪v,v⟫).re = _
    rw [Complex.re_ofReal_mul]
    exact congrArg (d*·) (inner_self_eq_norm_sq (𝕜 := ℂ) v)
  have ht := hsq x hx'
  rw [hx,one_pow,mul_one] at ht
  have hd : 0 ≤ d := ht ▸ sq_nonneg _
  have hdx : ‖D x‖ = Real.sqrt d := by rw [← ht,Real.sqrt_sq (norm_nonneg _)]
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg d)
    intro v
    have hh : ‖D (D v)‖ = Real.sqrt d * ‖D v‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (by positivity : 0 ≤ Real.sqrt d * ‖D v‖)).mp
      rw [hsq (D v) (h3 v),mul_pow,Real.sq_sqrt hd]
    have hv := (RCLike.re_le_norm ⟪v,D (D v)⟫).trans (norm_inner_le_norm _ _)
    rw [← hsym,inner_self_eq_norm_sq,hh,sq,← mul_assoc,mul_comm ‖v‖] at hv
    rcases (norm_nonneg (D v)).eq_or_lt with h|h
    · change ‖D v‖ ≤ Real.sqrt d * ‖v‖
      rw [← h]
      positivity
    · exact le_of_mul_le_mul_right hv h
  · rw [← hdx]
    simpa only [hx,mul_one] using D.le_opNorm x

theorem state_variation [CompleteSpace H] (x y : H)
    (hs : NormalState σ) :
    (⟪x,σ x⟫).re - (⟪y,σ y⟫).re ≤ ‖rankOne x - rankOne y‖ := by
  obtain ⟨_,ι,_,p,e,hp,ht,he,hv⟩ := hs
  have hsum := ht.mul_left ‖rankOne x - rankOne y‖
  rw [mul_one] at hsum
  refine hasSum_le ?_ ((eval_sum hv x).sub (eval_sum hv y)) hsum
  intro i
  have h := (Complex.re_le_norm ⟪e i,(rankOne x - rankOne y) (e i)⟫).trans
    ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((rankOne x - rankOne y).le_opNorm _) (norm_nonneg _)))
  rw [ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re,pure_test,pure_test,
      he,mul_one,one_mul] at h
  rw [← mul_sub,mul_comm _ (p i)]
  exact mul_le_mul_of_nonneg_left h (hp i)

theorem plus_distance (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ho : ⟪a,b⟫ = 0)
    (hψ : ‖ψ‖ = 1) :
    ‖rankOne ψ - rankOne (plus a b)‖ ≤ ‖a+b - (Real.sqrt 2 : ℂ) • ψ‖ / Real.sqrt 2 := by
  rw [projection_distance hψ (orthonormal_pair ha hb ho).1]
  have hd := approx_test ha hb ho hψ
  have hr : 0 < Real.sqrt 2 := by positivity
  apply Real.sqrt_le_iff.mpr
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact ⟨by positivity,by linarith⟩

#print axioms projection_distance
#print axioms state_variation
#print axioms plus_distance
end Detector.Marginal
