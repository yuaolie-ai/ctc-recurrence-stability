import ProgramCoherenceBalanced

/-! A two-level example with a strictly positive minimum. The shared
phase is +1 and the other eigenvalue is -1. -/
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Marginal
open Detector.Return Detector.FieldCuts Detector.Autonomy Detector.Trial
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
variable {ι : Type*} {p : ℝ}

open Detector.Resonant

def signUnit : ℂ ≃ₗᵢ[ℂ] ℂ where
  toFun x := -x
  invFun x := -x
  left_inv := neg_neg
  right_inv := neg_neg
  map_add' x y := by simp [add_comm]
  map_smul' z x := by simp
  norm_map' x := norm_neg x

def phaseFlip : Joint ℂ ≃ₗᵢ[ℂ] Joint ℂ :=
  controlled (LinearIsometryEquiv.refl ℂ ℂ) signUnit

theorem qubit_nonunique (e : HilbertBasis ι ℂ (Joint ℂ))
    (hp : 0 < p) (hq : p < 1) :
    TwoOptima e (LinearIsometryEquiv.refl ℂ (Joint ℂ)) phaseFlip
      (plus (pair 1 0) (pair 0 1)) p (p/2) := by
  apply balanced_nonunique (z := 1) (w := -1)
  · intro x
    exact (one_smul ℂ x).symm
  · rw [one_smul]
    change pair (1:ℂ) (-0) = _
    rw [neg_zero]
  · rw [pair_scale,smul_zero,smul_eq_mul,mul_one]
    rfl
  · norm_num
  · rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),inner_split]
    simp
  · rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),inner_split]
    simp
  · rw [inner_split]
    simp
  · exact hp
  · exact hq

#print axioms qubit_nonunique
end Detector.Marginal
