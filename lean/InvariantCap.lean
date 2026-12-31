import InvariantCapBasis

/-! A normal invariant state's weight on a test vector is bounded above by
the maximal overlap of the vector with a unit eigenvector of the dynamics.
Only the support of the density needs a simultaneous eigenbasis. -/
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Marginal
open Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : H ≃ₗᵢ[ℂ] H} {R : H →L[ℂ] H} {v : H} {a : ℝ}

theorem invariant_cap (hR : BranchState U R)
    (hv : ∀ (x : H) (z : ℂ), ‖x‖ = 1 → U x = z • x → ‖⟪x,v⟫‖^2 ≤ a) :
    (⟪v,R v⟫).re ≤ a := by
  obtain ⟨s,b,p,hp,he,hu⟩ := branch_diagonal hR
  have ht : HasSum p 1 := by
    apply (basis_of_normalState hR.1 b).2.2.congr_fun
    intro i
    rw [he,inner_smul_right,Complex.re_ofReal_mul]
    have hn : (⟪b i,b i⟫).re = ‖b i‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [hn,b.orthonormal.1 i,one_pow,mul_one]
  have hsum : HasSum (fun i => p i * ‖⟪b i,v⟫‖^2) (⟪v,R v⟫).re := by
    apply (Complex.hasSum_re (b.hasSum_inner_mul_inner v (R v))).congr_fun
    intro i
    rw [← hR.1.1,he,inner_smul_left,Complex.conj_ofReal,mul_left_comm,
      Complex.re_ofReal_mul,mul_comm ⟪v,b i⟫ ⟪b i,v⟫,← inner_conj_symm v (b i),Complex.mul_conj,
      Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have hsum' := ht.mul_right a
  rw [one_mul] at hsum'
  apply hasSum_le _ hsum hsum'
  intro i
  by_cases hz : p i = 0
  · simp [hz]
  obtain ⟨z,hz⟩ := hu i hz
  exact mul_le_mul_of_nonneg_left (hv _ z (b.orthonormal.1 i) hz) (hp i)

#print axioms invariant_cap
end Detector.Marginal
