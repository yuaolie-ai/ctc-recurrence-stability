import TwoLimits

/-! A contraction detecting a rank-one probability in the dual norm. -/
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
namespace Detector.Return

theorem reflect_test {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : H) (hu : ‖u‖ ≤ 1) :
    ∃ A : H →L[ℂ] H, ‖A‖ ≤ 1 ∧ ∀ v, ⟪v,A v⟫ = ((2 * ‖⟪u,v⟫‖^2 - ‖v‖^2 : ℝ) : ℂ) := by
  let L := (innerSL ℂ u).smulRight u
  let A := (2:ℂ) • L - ContinuousLinearMap.id ℂ H
  have app (v : H) : A v = (2:ℂ) • (⟪u,v⟫ • u) - v := rfl
  have he (v : H) : ⟪v,(2:ℂ) • (⟪u,v⟫ • u)⟫ = ((2 * ‖⟪u,v⟫‖^2 : ℝ):ℂ) := by
    rw [inner_smul_right,inner_smul_right,← inner_conj_symm v u,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul,Complex.ofReal_ofNat]
  refine ⟨A,?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul,app,norm_sub_rev]
    have h : ‖v - (2:ℂ) • (⟪u,v⟫ • u)‖^2 ≤ ‖v‖^2 := by
      rw [norm_sub_sq (𝕜 := ℂ),he]
      change ‖v‖^2 - 2 * (((2 * ‖⟪u,v⟫‖^2 : ℝ):ℂ).re) + _ ≤ _
      rw [Complex.ofReal_re,norm_smul,norm_smul, Complex.norm_ofNat]
      have h₁ := pow_le_pow_left₀ (norm_nonneg _) hu 2
      nlinarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg ‖⟪u,v⟫‖)]
    exact le_of_sq_le_sq h (norm_nonneg _)
  · intro v
    rw [app,inner_sub_right,he,inner_self_eq_norm_sq_to_K,Complex.ofReal_sub, Complex.ofReal_pow]
    rfl

#print axioms reflect_test
end Detector.Return
end
