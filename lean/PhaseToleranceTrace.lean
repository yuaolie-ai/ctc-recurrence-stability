import PhaseGap
import DensityTrace
import MarginalTrial

/-! Sharp trace-norm estimates on an arbitrary Hilbert space.
The witness acts only on two orthogonal rays. The tested operator is
not assumed to be supported on those rays. -/
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
namespace Detector.Tolerance
open Detector.Return Detector.Trial
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {x y : H} {c : ℂ}
set_option maxHeartbeats 1000000

def cross (x y : H) (c : ℂ) : H →L[ℂ] H :=
  c • (innerSL ℂ y).smulRight x + conj c • (innerSL ℂ x).smulRight y

theorem cross_apply (x y : H) (c : ℂ) (v : H) :
    cross x y c v = c • (⟪y,v⟫ • x) + conj c • (⟪x,v⟫ • y) := rfl

theorem cross_entry (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x,y⟫ = 0) (c : ℂ) :
    ⟪x,cross x y c y⟫ = c := by
  simp [cross_apply,inner_self_eq_norm_sq_to_K,inner_smul_right,hx,hy,hxy]

theorem cross_symm (x y : H) (c : ℂ) (u v : H) :
    ⟪cross x y c u,v⟫ = ⟪u,cross x y c v⟫ := by
  simp only [cross_apply,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    inner_conj_symm,starRingEnd_self_apply]
  ring

theorem cross_contraction (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x,y⟫ = 0)
    (hc : ‖c‖ = 1) : ‖cross x y c‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  have h := pythagoras hx hy hxy v
  rw [projection_sq hx hy hxy] at h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [cross_apply,norm_add_sq (𝕜 := ℂ)]
  simp only [norm_smul,hx,hy,Complex.norm_conj,hc,one_mul,mul_one,
    inner_smul_left,inner_smul_right,hxy,mul_zero,map_zero]
  nlinarith [sq_nonneg ‖v - projection x y v‖]

variable [CompleteSpace H] {A : H →L[ℂ] H}
private theorem align (m : ℂ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ c * conj m + conj c * m = ((2*‖m‖:ℝ):ℂ) := by
  by_cases hm : m = 0
  · exact ⟨1,norm_one,by simp [hm]⟩
  have ht := norm_ne_zero_iff.mpr hm
  refine ⟨m / ‖m‖, by rw [norm_div,Complex.norm_real,norm_norm,div_self ht],?_⟩
  rw [map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm (conj m),
    Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow,
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  field_simp [Complex.ofReal_ne_zero.mpr ht]
  ring

/-- Any self-adjoint trace-class operator, with no restriction on its complement. -/
theorem matrix_lower (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x,y⟫ = 0)
    (ht : TraceClass A) (hs : ∀ u v, ⟪A u,v⟫ = ⟪u,A v⟫) :
    ‖⟪x,A y⟫‖ ≤ singularNorm A / 2 := by
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℂ H
  obtain ⟨c,hc,he⟩ := align ⟪x,A y⟫
  have h : HasSum (fun j => ⟪b j,cross x y c (A (b j))⟫) ((2*‖⟪x,A y⟫‖:ℝ):ℂ) := by
    rw [← he,inner_conj_symm,← hs x y]
    apply (((b.hasSum_inner_mul_inner (A y) x).mul_left c).add
      ((b.hasSum_inner_mul_inner (A x) y).mul_left (conj c))).congr_fun
    intro j
    simp only [cross_apply,hs,inner_add_right,inner_smul_right]
  have htest : 2*‖⟪x,A y⟫‖ ∈ dualValues b A := by
    refine ⟨cross x y c,cross_contraction hx hy hxy hc,?_⟩
    rw [h.tsum_eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [← (trace_duality b ht).2.2.1,traceNorm]
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
  exact le_csSup ((trace_class_iff b A).mp ht) htest

/-- Equality for a pure off-diagonal block. -/
theorem cross_exact (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x,y⟫ = 0) (c : ℂ) :
    TraceClass (cross x y c) ∧ singularNorm (cross x y c) / 2 = ‖c‖ := by
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℂ H
  have hb : 2*‖c‖ ∈ upperBounds (dualValues b (cross x y c)) := by
    rintro _ ⟨B,hB,rfl⟩
    have h : HasSum (fun j => ⟪b j,B (cross x y c (b j))⟫)
        (c * ⟪y,B x⟫ + conj c * ⟪x,B y⟫) := by
      apply (((b.hasSum_inner_mul_inner y (B x)).mul_left c).add
        ((b.hasSum_inner_mul_inner x (B y)).mul_left (conj c))).congr_fun
      intro j
      simp only [cross_apply,map_add,map_smul,inner_add_right,inner_smul_right]
    rw [h.tsum_eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_conj, two_mul]
    have h₁ := (norm_inner_le_norm (𝕜 := ℂ) y (B x)).trans
      (mul_le_mul_of_nonneg_left (B.le_opNorm x) (norm_nonneg _))
    have h₂ := (norm_inner_le_norm (𝕜 := ℂ) x (B y)).trans
      (mul_le_mul_of_nonneg_left (B.le_opNorm y) (norm_nonneg _))
    rw [hx,hy,one_mul,mul_one] at h₁ h₂
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (h₁.trans hB))
      (mul_le_of_le_one_right (norm_nonneg _) (h₂.trans hB))
  have ht := (trace_class_iff b _).mpr ⟨_,hb⟩
  refine ⟨ht,le_antisymm ?_ ?_⟩
  · rw [← (trace_duality b ht).2.2.1,div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
    exact csSup_le ⟨_,0,by simp,rfl⟩ hb
  · simpa only [cross_entry hx hy hxy] using matrix_lower hx hy hxy ht (cross_symm _ _ _)

#print axioms matrix_lower
#print axioms cross_exact
end Detector.Tolerance
