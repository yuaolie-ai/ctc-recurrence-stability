import TwoLimits

/-! Rotate a contractive observable to make a chosen complex difference real,
then rescale its real quadratic form to the interval of effect probabilities. -/
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
namespace Detector.Return

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem rotate_test (A : H →L[ℂ] H) (hA : ‖A‖ ≤ 1) (z : ℂ) :
    ∃ (b : ℂ) (B : H →L[ℂ] H), (b*z).re = ‖z‖ ∧
      (∀ v, (⟪v,B v⟫).re = (‖v‖^2+(b*⟪v,A v⟫).re)/2) ∧
      (∀ v, 0 ≤ (⟪v,B v⟫).re ∧ (⟪v,B v⟫).re ≤ ‖v‖^2) := by
  let b := (‖z‖ : ℂ)⁻¹ * conj z
  let B := ((1/2 : ℝ) : ℂ) • (ContinuousLinearMap.id ℂ H + b • A)
  have hb : ‖b‖ ≤ 1 := by
    by_cases hz : z = 0
    · simp [b,hz]
    · dsimp only [b]
      rw [norm_mul,norm_inv,Complex.norm_real,norm_norm,Complex.norm_conj,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have he (v : H) : (⟪v,B v⟫).re = (‖v‖^2 + (b*⟪v,A v⟫).re)/2 := by
    have hv : (⟪v,v⟫).re = ‖v‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
    dsimp only [B]
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.id_apply,ContinuousLinearMap.smul_apply,inner_smul_right,
      inner_add_right,inner_smul_right,Complex.re_ofReal_mul,Complex.add_re,hv]
    ring
  refine ⟨b,B,?_,he,fun v => ?_⟩
  · by_cases hz : z = 0
    · simp [hz]
    · have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      dsimp only [b]
      rw [mul_assoc,mul_comm (conj z),Complex.mul_conj,Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow,sq,← mul_assoc,inv_mul_cancel₀ hn,one_mul,Complex.ofReal_re]
  · have h : |(b*⟪v,A v⟫).re| ≤ ‖v‖^2 := calc
      _ ≤ ‖b*⟪v,A v⟫‖ := Complex.abs_re_le_norm _
      _ = ‖b‖ * ‖⟪v,A v⟫‖ := norm_mul _ _
      _ ≤ ‖⟪v,A v⟫‖ := mul_le_of_le_one_left (norm_nonneg _) hb
      _ ≤ ‖v‖ * ‖A v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_left
        ((A.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hA)) (norm_nonneg _)
      _ = _ := (sq _).symm
    rw [he]
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    constructor <;> linarith

#print axioms rotate_test
end Detector.Return
