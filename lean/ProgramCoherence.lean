import CostAttainFock

/-! When the off branch is scalar, the lower-left block has range in
the matching eigenspace of the on branch. A positive state whose right
compression kills this space must therefore be diagonal. -/
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Marginal
open Detector.Return Detector.FieldCuts Detector.Autonomy Detector.Trial
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι : Type*} {e : HilbertBasis ι ℂ H}
  {V U : H ≃ₗᵢ[ℂ] H} {p : ℝ} {z w : ℂ} {a b ψ : H}
  {σ τ : Joint H →L[ℂ] Joint H}

variable [CompleteSpace H]

theorem diagonal_of_phase_kernel (hv : ∀ x, V x = z • x)
    (hs : ProgramState e V U p σ)
    (hk : ∀ x, U x = z • x → RightBlock σ x = 0) :
    σ = diagJoint (LeftBlock σ) (RightBlock σ) := by
  obtain ⟨hsym,hpos,_,_,hc⟩ := hs
  obtain ⟨R,hR,hroot⟩ := operator_root σ hsym hpos
  have lower (x : H) : σ (pair x 0) true = 0 := by
    let y := σ (pair x 0) true
    have he : controlled V U (pair x 0) = z • pair x 0 := by
      change pair (V x) (U 0) = _
      rw [hv,map_zero,pair_scale,smul_zero]
    have hi := hc (pair x 0)
    rw [he,map_smul] at hi
    have hm : U y = z • y := congrArg (fun u : Joint H => u true) hi
    have hk' : σ (pair 0 y) true = 0 := hk y hm
    have hr : R (pair 0 y) = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      rw [hR,hroot,inner_split,fst,snd,hk',inner_zero_left,inner_zero_right,add_zero]
    have hz : σ (pair 0 y) = 0 := by rw [← hroot,hr,map_zero]
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    have hh := hsym (pair x 0) (pair 0 y)
    rw [hz,inner_zero_right,inner_split,fst,snd,inner_zero_right,zero_add] at hh
    exact hh
  have upper (x : H) : σ (pair 0 x) false = 0 := by
    let y := σ (pair 0 x) false
    have hh := hsym (pair 0 x) (pair y 0)
    simp only [inner_split,fst,snd,lower,inner_zero_left,inner_zero_right,add_zero] at hh
    exact (inner_self_eq_zero (𝕜 := ℂ)).mp hh
  apply ContinuousLinearMap.ext
  intro v
  have he : pair (v false) 0 + pair 0 (v true) = v := by
    apply PiLp.ext
    intro i
    cases i <;> simp
  change σ v = pair (σ (pair (v false) 0) false) (σ (pair 0 (v true)) true)
  conv_lhs => rw [← he,map_add]
  apply PiLp.ext
  intro i
  cases i <;> simp only [PiLp.add_apply,fst,snd,upper,lower,zero_add,add_zero]

theorem program_unique_of_phase_kernel (hv : ∀ x, V x = z • x)
    (hs : ProgramState e V U p σ) (ht : ProgramState e V U p τ)
    (hl : LeftBlock σ = LeftBlock τ) (hr : RightBlock σ = RightBlock τ)
    (hk : ∀ x, U x = z • x → RightBlock σ x = 0) : σ = τ := by
  have hk' : ∀ x, U x = z • x → RightBlock τ x = 0 := by rw [← hr]; exact hk
  exact (diagonal_of_phase_kernel hv hs hk).trans
    (by rw [hl,hr]; exact (diagonal_of_phase_kernel hv ht hk').symm)

#print axioms diagonal_of_phase_kernel
#print axioms program_unique_of_phase_kernel
end Detector.Marginal
