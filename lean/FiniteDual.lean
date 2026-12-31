import StateCompact

/-! Boundedness of the tested trace pairings already implies compactness.
For each finite set F of basis indices, the test is a scaled finite
projection times the adjoint. Its diagonal series has finite support,
so this implication does not assume any convergence of infinite traces. -/
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Return

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {κ : Type*}

private def truncateBasis (b : HilbertBasis κ ℂ H) (F : Finset κ) : H →L[ℂ] H :=
  ∑ i ∈ F, rankOne (b i)

private theorem truncate_apply (b : HilbertBasis κ ℂ H) (F : Finset κ) (x : H) :
    truncateBasis b F x = ∑ i ∈ F, ⟪b i,x⟫ • b i := by
  simp only [truncateBasis,rankOne,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply,innerSL_apply]

private theorem truncate_in (b : HilbertBasis κ ℂ H) (F : Finset κ) (x : H)
    (j : κ) (hj : j ∈ F) : ⟪b j,truncateBasis b F x⟫ = ⟪b j,x⟫ := by
  rw [truncate_apply]
  exact b.orthonormal.inner_right_sum (fun i => ⟪b i,x⟫) hj

private theorem truncate_out (b : HilbertBasis κ ℂ H) (F : Finset κ) (x : H)
    (j : κ) (hj : j ∉ F) : ⟪b j,truncateBasis b F x⟫ = 0 := by
  rw [truncate_apply,inner_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hji : j ≠ i := fun h => hj (h.symm ▸ hi)
  rw [inner_smul_right,b.orthonormal.inner_eq_zero hji,mul_zero]

private theorem truncate_contract (b : HilbertBasis κ ℂ H) (F : Finset κ) :
    ‖truncateBasis b F‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  let P := truncateBasis b F
  have he : ⟪P x,P x⟫ = ⟪P x,x⟫ := by
    conv_lhs => lhs; rw [show P = truncateBasis b F from rfl,truncate_apply]
    conv_rhs => lhs; rw [show P = truncateBasis b F from rfl,truncate_apply]
    rw [sum_inner,sum_inner]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_smul_left,inner_smul_left,truncate_in b F x i hi]
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have h := sq_nonneg ‖P x-x‖
  rw [norm_sub_sq (𝕜 := ℂ),← he,inner_self_eq_norm_sq] at h
  change ‖P x‖^2 ≤ _
  linarith

variable [CompleteSpace H]

private theorem finite_dual_eval (b : HilbertBasis κ ℂ H) (X : H →L[ℂ] H) (F : Finset κ) :
    let A := (truncateBasis b F).comp (ContinuousLinearMap.adjoint X)
    let C := 1 + ‖ContinuousLinearMap.adjoint X‖
    ∑ j ∈ F, ‖X (b j)‖^2 =
      C * (∑' j, ⟪b j,(((C⁻¹:ℝ):ℂ) • A) (X (b j))⟫).re := by
  intro A C
  have hc : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)
  rw [tsum_eq_sum (s := F),Complex.re_sum,Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [ContinuousLinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul]
    dsimp only [A,ContinuousLinearMap.comp_apply]
    rw [truncate_in b F _ j hj,ContinuousLinearMap.adjoint_inner_right,
      mul_inv_cancel_left₀ hc.ne']
    exact norm_sq_eq_re_inner (𝕜 := ℂ) _
  · intro j hj
    dsimp only [A,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply]
    rw [inner_smul_right,truncate_out b F _ j hj,mul_zero]

theorem bounded_dual_compact (b : HilbertBasis κ ℂ H) (X : H →L[ℂ] H)
    (h : BddAbove {r : ℝ | ∃ A : H →L[ℂ] H, ‖A‖ ≤ 1 ∧
      r = ‖∑' j, ⟪b j,A (X (b j))⟫‖}) : SeqCompactOp X := by
  obtain ⟨M,hM⟩ := h
  let C := 1 + ‖ContinuousLinearMap.adjoint X‖
  have hc : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)
  apply finite_trace_compact b X
  apply summable_of_sum_le (fun _ => sq_nonneg _) (c := C * M)
  intro F
  let A := (truncateBasis b F).comp (ContinuousLinearMap.adjoint X)
  have hA : ‖A‖ ≤ C := by
    refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_).trans
      (le_add_of_nonneg_left zero_le_one)
    exact mul_le_of_le_one_left (norm_nonneg _) (truncate_contract b F)
  have hh : ‖((C⁻¹:ℝ):ℂ) • A‖ ≤ 1 := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),
      ← div_eq_inv_mul,div_le_one hc]
    exact hA
  rw [finite_dual_eval]
  exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans
    (hM ⟨_,hh,rfl⟩)) hc.le

#print axioms bounded_dual_compact
end Detector.Return
end
