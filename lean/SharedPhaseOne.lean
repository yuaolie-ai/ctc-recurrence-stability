import SharedPhase

/-! At deterministic program probabilities a zero trace compression
annihilates the entire corresponding column by positivity. No spectral
restriction on either branch is required. -/
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Marginal
open Detector.Return Detector.FieldCuts Detector.Autonomy Detector.Trial
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι : Type*} {b : HilbertBasis ι ℂ H}
  {V U : H ≃ₗᵢ[ℂ] H} {p : ℝ} {z w : ℂ} {a v : H}
  {σ τ : Joint H →L[ℂ] Joint H}

variable [CompleteSpace H]

theorem zero_program_column (J : H →L[ℂ] Joint H)
    (hs : ProgramState b V U p σ)
    (ht : HasSum (fun i => (⟪J (b i),σ (J (b i))⟫).re) 0) (x : H) :
    σ (J x) = 0 := by
  obtain ⟨R,hR,hr⟩ := operator_root σ hs.1 hs.2.1
  have he (i : ι) : R (J (b i)) = 0 := by
    have hh := le_antisymm ((ht.summable.le_tsum i
      (fun j _ => hs.2.1 (J (b j)))).trans_eq ht.tsum_eq) (hs.2.1 (J (b i)))
    rw [← hr,← hR] at hh
    have hz : ‖R (J (b i))‖^2 = 0 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).trans hh
    simpa using hz
  have hz : R (J x) = 0 := by
    have hh := R.hasSum (J.hasSum (b.hasSum_repr x))
    simp only [map_smul,he,smul_zero] at hh
    exact hh.unique hasSum_zero
  rw [← hr,hz,map_zero]

theorem program_one_diag (hs : ProgramState b V U 1 σ) :
    σ = diagJoint 0 (RightBlock σ) := by
  let J : H →L[ℂ] Joint H := FieldCuts.join.comp (ContinuousLinearMap.inl ℂ H H)
  have ht : HasSum (fun i => (⟪J (b i),σ (J (b i))⟫).re) 0 := by
    change HasSum (fun i => (⟪pair (b i) 0,σ (pair (b i) 0)⟫).re) 0
    simp only [inner_split,fst,snd,inner_zero_left,add_zero]
    exact (sub_self (1:ℝ)) ▸ hs.2.2.1
  have hl (x : H) : σ (pair x 0) = 0 := zero_program_column J hs ht x
  have hu (x : H) : σ (pair 0 x) false = 0 := by
    let y := σ (pair 0 x) false
    have hh := hs.1 (pair 0 x) (pair y 0)
    rw [hl,inner_zero_right,inner_split,fst,snd,inner_zero_right,add_zero] at hh
    exact (inner_self_eq_zero (𝕜 := ℂ)).mp hh
  apply ContinuousLinearMap.ext
  intro x
  have he : pair (x false) 0 + pair 0 (x true) = x := by
    apply PiLp.ext
    intro i
    cases i <;> simp
  change σ x = pair 0 (σ (pair 0 (x true)) true)
  conv_lhs => rw [← he,map_add,hl,zero_add]
  apply PiLp.ext
  intro i
  cases i
  · exact hu _
  · rfl

theorem program_unique_one (hs : ProgramState b V U 1 σ)
    (ht : ProgramState b V U 1 τ) (hr : RightBlock σ = RightBlock τ) :
    σ = τ := by
  exact (program_one_diag hs).trans (by rw [hr]; exact (program_one_diag ht).symm)

theorem program_zero_diag (hs : ProgramState b V U 0 σ) :
    σ = diagJoint (LeftBlock σ) 0 := by
  let J : H →L[ℂ] Joint H := FieldCuts.join.comp (ContinuousLinearMap.inr ℂ H H)
  have ht : HasSum (fun i => (⟪J (b i),σ (J (b i))⟫).re) 0 := by
    change HasSum (fun i => (⟪pair 0 (b i),σ (pair 0 (b i))⟫).re) 0
    simp only [inner_split,fst,snd,inner_zero_left,zero_add]
    exact hs.2.2.2.1
  have hr (x : H) : σ (pair 0 x) = 0 := zero_program_column J hs ht x
  have hl (x : H) : σ (pair x 0) true = 0 := by
    let y := σ (pair x 0) true
    have hh := hs.1 (pair x 0) (pair 0 y)
    rw [hr,inner_zero_right,inner_split,fst,snd,inner_zero_right,zero_add] at hh
    exact (inner_self_eq_zero (𝕜 := ℂ)).mp hh
  apply ContinuousLinearMap.ext
  intro x
  have he : pair (x false) 0 + pair 0 (x true) = x := by
    apply PiLp.ext
    intro i
    cases i <;> simp
  change σ x = pair (σ (pair (x false) 0) false) 0
  conv_lhs => rw [← he,map_add,hr,add_zero]
  apply PiLp.ext
  intro i
  cases i
  · rfl
  · exact hl _

#print axioms zero_program_column
#print axioms program_one_diag
#print axioms program_unique_one
#print axioms program_zero_diag
end Detector.Marginal
