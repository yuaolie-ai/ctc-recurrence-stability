import Complete42

/-! Singular values via a complete eigenbasis of X*X. No sorting convention
is needed for the unconditional sum. Zero eigenvalues are retained. -/
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι κ : Type*} {X : H →L[ℂ] H} {e : HilbertBasis ι ℂ H} {s : ι → ℝ}

structure SingularSystem (X : H →L[ℂ] H) (e : HilbertBasis ι ℂ H) (s : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ s i
  gram : ∀ i x, ⟪X (e i),X x⟫ = (s i : ℂ)^2 * ⟪e i,x⟫

namespace SingularSystem

def leftVec (X : H →L[ℂ] H) (e : HilbertBasis ι ℂ H) (s : ι → ℝ) (i : ι) :=
  (s i : ℂ)⁻¹ • X (e i)

def test (X : H →L[ℂ] H) (e : HilbertBasis ι ℂ H) (s : ι → ℝ) (F : Finset ι) :=
  ∑ i ∈ F, (innerSL ℂ (leftVec X e s i)).smulRight (e i)

variable (h : SingularSystem X e s)
include h

theorem size (i : ι) : ‖X (e i)‖ = s i := by
  have hh := h.gram i (e i)
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,e.orthonormal.norm_eq_one] at hh
  apply (sq_eq_sq₀ (norm_nonneg _) (h.nonneg i)).mp
  apply Complex.ofReal_injective
  simpa using hh

theorem recover (i : ι) : (s i:ℂ) • leftVec X e s i = X (e i) := by
  by_cases hz : s i = 0
  · have hx := norm_eq_zero.mp ((h.size i).trans hz)
    simp [hz,hx]
  · exact smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hz) _

theorem eval (i : ι) (x : H) : ⟪leftVec X e s i,X x⟫ = (s i:ℂ) * ⟪e i,x⟫ := by
  rw [leftVec,inner_smul_left,map_inv₀,Complex.conj_ofReal,h.gram,← mul_assoc]
  by_cases hz : s i = 0
  · simp [hz]
  · rw [sq,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hz)]

theorem test_norm (F : Finset ι) : ‖test X e s F‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  let u := leftVec X e s
  let c (i : ι) := ⟪u i,x⟫
  let w := ∑ i ∈ F, c i • u i
  have hw (i : ι) (hi : i ∈ F) : ⟪u i,w⟫ = c i := by
    dsimp only [w]
    rw [inner_sum,Finset.sum_eq_single_of_mem i hi]
    · by_cases hz : s i = 0
      · simp [u,c,leftVec,hz]
      have hh : ‖u i‖ = 1 := by
        rw [show u i = (s i : ℂ)⁻¹ • X (e i) from rfl,norm_smul,norm_inv,Complex.norm_real,
          Real.norm_eq_abs,abs_of_nonneg (h.nonneg i),h.size,inv_mul_cancel₀ hz]
      simp [inner_smul_right,inner_self_eq_norm_sq_to_K,hh]
    · intro j _ hji
      rw [inner_smul_right,show u j = (s j : ℂ)⁻¹ • X (e j) from rfl,inner_smul_right,
        h.eval i (e j),e.orthonormal.inner_eq_zero hji.symm]
      simp
  have hwe : ⟪w,w⟫ = ⟪w,x⟫ := by
    conv_lhs => lhs; change ∑ i ∈ F, c i • u i
    rw [sum_inner]
    conv_rhs => lhs; change ∑ i ∈ F, c i • u i
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_smul_left,inner_smul_left,hw i hi]
  have hte : test X e s F x = ∑ i ∈ F, c i • e i := by
    simp only [test,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
      innerSL_apply,c,u]
  have ht : ⟪test X e s F x,test X e s F x⟫ = ⟪w,x⟫ := by
    rw [hte,sum_inner,show w = ∑ i ∈ F, c i • u i from rfl,sum_inner]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_smul_left,e.orthonormal.inner_right_sum c hi,inner_smul_left]
  have hwt : ‖test X e s F x‖^2 = ‖w‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ) w,ht,hwe]
  have hwx : ‖w‖^2 ≤ ‖x‖^2 := by
    have hb := sq_nonneg ‖w - x‖
    rw [norm_sub_sq (𝕜 := ℂ),← hwe,← norm_sq_eq_re_inner] at hb
    linarith
  rw [one_mul]
  exact le_of_sq_le_sq (hwt.le.trans hwx) (norm_nonneg _)

theorem finite_trace (b : HilbertBasis κ ℂ H) (F : Finset ι) :
    HasSum (fun j => ⟪b j,test X e s F (X (b j))⟫) ((∑ i ∈ F, s i : ℝ):ℂ) := by
  rw [Complex.ofReal_sum]
  have hh (i : ι) (_hi : i ∈ F) :
      HasSum (fun j => (s i:ℂ) * (⟪e i,b j⟫ * ⟪b j,e i⟫)) (s i:ℂ) := by
    simpa [inner_self_eq_norm_sq_to_K,e.orthonormal.norm_eq_one] using
      (b.hasSum_inner_mul_inner (e i) (e i)).mul_left (s i:ℂ)
  apply (hasSum_sum hh).congr_fun
  intro j
  rw [test,ContinuousLinearMap.sum_apply,inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ContinuousLinearMap.smulRight_apply,innerSL_apply,h.eval,inner_smul_right,mul_assoc]

#print axioms size
#print axioms recover
#print axioms eval
#print axioms test_norm
#print axioms finite_trace
end SingularSystem
end Detector.Return
