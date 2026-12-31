import OneAtom

/-! If one phase carries the full target ray then the minimum vanishes,
including the singular case p = 1. -/
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
namespace Detector.Marginal
open Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type*} (b : HilbertBasis ι ℂ H)
  {U V : H ≃ₗᵢ[ℂ] H} {ψ : H} {p : ℝ} {z i : ℂ}

theorem full_axis (hψ : ‖ψ‖ = 1) (ha : atom U ψ i = 1) : axis U ψ i = ψ := by
  have hn := (axis_spec U ψ i).2.1 (by rw [ha]; exact zero_lt_one)
  have hh : ‖ψ - axis U ψ i‖^2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ),axis_pair,ha,hψ,hn]
    norm_num
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hh))).symm

theorem full_atom (hψ : ‖ψ‖ = 1) (hV : ∀ x, V x = z • x)
    (hp : 0 < p) (hq : p ≤ 1) (ha : atom U ψ i = 1) :
    IsLeast (jointCosts b V U ψ p) 0 ∧
    ∀ σ, ProgramState b V U p σ → singularNorm (rankOne ψ - dataMargin σ)/2 ≤ 0 →
      LeftBlock σ = ((1-p:ℝ):ℂ) • rankOne ψ ∧ RightBlock σ = (p:ℂ) • rankOne ψ := by
  have hU := (axis_spec U ψ i).1
  rw [full_axis hψ ha] at hU
  have ht : BranchState U (rankOne ψ) := ⟨normal_pure hψ,phase_pure hU⟩
  have h1 : ⟪ψ,ψ⟫ = 1 := by rw [inner_self_eq_norm_sq_to_K,hψ]; simp
  have ht' : (⟪ψ,rankOne ψ ψ⟫).re = 1 := by rw [pure_test,h1,norm_one,one_pow]
  apply optimal_certificate b hψ hψ hV hp hq le_rfl (by rw [h1]; exact one_ne_zero) ht
  · rw [mix,← add_smul,← Complex.ofReal_add,sub_add_cancel,Complex.ofReal_one,one_smul,
      sub_self,Complex.ofReal_zero,zero_smul]
  · intro R hR
    rw [ht']
    exact one_test hR.1 hψ
  · intro R hR he
    exact one_pure hψ hR.1 (by rw [he,ht'])

theorem degenerate_atom (hψ : ‖ψ‖ = 1) (hV : ∀ x, V x = z • x)
    (ha : atom U ψ i = 1) :
    IsLeast (jointCosts b V U ψ 1) 0 ∧
    ∀ σ, ProgramState b V U 1 σ → singularNorm (rankOne ψ - dataMargin σ)/2 ≤ 0 →
      LeftBlock σ = 0 ∧ RightBlock σ = rankOne ψ := by
  simpa using full_atom b hψ hV zero_lt_one le_rfl ha

#print axioms full_axis
#print axioms full_atom
#print axioms degenerate_atom
end Detector.Marginal
