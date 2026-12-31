import SharedPhaseOne

/-! With the program certainly off, the on branch may be an arbitrary
unitary, even one without invariant normal states. -/
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Marginal
open Detector.Return Detector.FieldCuts Detector.Autonomy Detector.Trial
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι : Type*} {b : HilbertBasis ι ℂ H}
  {V U : H ≃ₗᵢ[ℂ] H} {p : ℝ} {z w : ℂ} {a v : H}
  {σ τ : Joint H →L[ℂ] Joint H}

variable [CompleteSpace H]

theorem off_program (b : HilbertBasis ι ℂ H) (U : H ≃ₗᵢ[ℂ] H)
    {A : H →L[ℂ] H} (ha : BranchState V A) :
    ProgramState b V U 0 (diagJoint A 0) := by
  obtain ⟨h₁,h₂,h₃⟩ := (density_iff b).mpr ha.1
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x y
    change ⟪pair (A (x false)) 0,y⟫ = ⟪x,pair (A (y false)) 0⟫
    simp only [inner_split,fst,snd,inner_zero_left,inner_zero_right,h₁]
  · intro x
    change 0 ≤ (⟪x,pair (A (x false)) 0⟫).re
    rw [inner_split,fst,snd,inner_zero_right,add_zero]
    exact h₂ _
  · rw [sub_zero]
    exact h₃
  · change HasSum (fun i => (⟪b i,(0:H)⟫).re) 0
    simp
    exact hasSum_zero
  · intro x
    change pair (V (A (x false))) (U 0) = pair (A (V (x false))) 0
    rw [map_zero,ha.2]

theorem off_margin (hs : ProgramState b V U 0 σ) :
    NormalState (dataMargin σ) ∧ σ = diagJoint (dataMargin σ) 0 := by
  have hd := program_zero_diag hs
  have hr : RightBlock σ = 0 := by
    rw [hd]
    rfl
  rw [dataMargin,hr,add_zero]
  refine ⟨(density_iff b).mp ⟨?_,?_,?_⟩,hd⟩
  · intro x y
    have h := hs.1 (pair x 0) (pair y 0)
    simp only [inner_split,fst,snd,inner_zero_left,inner_zero_right,add_zero] at h
    exact h
  · intro x
    have h := hs.2.1 (pair x 0)
    simp only [inner_split,fst,snd,inner_zero_left,add_zero] at h
    exact h
  · simpa only [sub_zero] using hs.2.2.1

theorem program_unique_zero (b : HilbertBasis ι ℂ H) (U : H ≃ₗᵢ[ℂ] H)
    (hv : ‖v‖ = 1) (hV : ∀ x, V x = z • x) :
    IsLeast (jointCosts b V U v 0) 0 ∧
    ∀ σ, (ProgramState b V U 0 σ ∧ singularNorm (rankOne v - dataMargin σ)/2 = 0) ↔
      σ = diagJoint (rankOne v) 0 := by
  have hf : BranchState V (rankOne v) :=
    ⟨normal_pure hv,fun x => by rw [hV,hV,map_smul]⟩
  have hs := off_program b U hf
  have hm : dataMargin (diagJoint (rankOne v) 0) = rankOne v := by
    change rankOne v + (0:H →L[ℂ] H) = rankOne v
    rw [add_zero]
  have hz : singularNorm (rankOne v - dataMargin (diagJoint (rankOne v) 0))/2 = 0 := by
    rw [hm,singular_distance hv hf.1,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact le_antisymm (distance_le (fun x _ => by rw [pure_test,sub_self,abs_zero]))
      ((abs_nonneg _).trans (test_le _ _ 0 (by simp)))
  refine ⟨⟨⟨_,hs,hz.symm⟩,?_⟩,fun σ => ⟨?_,?_⟩⟩
  · rintro d ⟨ρ,hρ,rfl⟩
    rw [singular_distance hv (off_margin hρ).1,
      mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact (norm_nonneg _).trans (pure_op_le_distance hv (off_margin hρ).1)
  · rintro ⟨hσ,he⟩
    obtain ⟨hn,hd⟩ := off_margin hσ
    rw [singular_distance hv hn,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
    have eq := sub_eq_zero.mp (norm_le_zero_iff.mp ((pure_op_le_distance hv hn).trans_eq he))
    rw [eq]
    exact hd
  · rintro rfl
    exact ⟨hs,hz⟩

#print axioms off_program
#print axioms off_margin
#print axioms program_unique_zero
end Detector.Marginal
