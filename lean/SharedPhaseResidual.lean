import ProgramCoherenceStates
import PhaseRigid

/-! Add an incoherent on-branch residual to a pure coherent two-program
vector. Only the one matched phase needs to be occupied in both arms. -/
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

def addResidual (v a : H) (r s : ℝ) (B : H →L[ℂ] H) :=
  coupled v a 0 r s + diagJoint 0 B

theorem addResidual_left (v a : H) (r s : ℝ) (B : H →L[ℂ] H) :
    LeftBlock (addResidual v a r s B) = ((r^2:ℝ):ℂ) • rankOne v := by
  rw [← coupled_left v a 0 r s]
  apply ContinuousLinearMap.ext
  intro x
  change (coupled v a 0 r s (pair x 0) + pair 0 (B 0)) false = _
  rw [PiLp.add_apply,fst,add_zero]
  rfl

theorem addResidual_right (v a : H) (r s : ℝ) (B : H →L[ℂ] H) :
    RightBlock (addResidual v a r s B) = ((s^2:ℝ):ℂ) • rankOne a + B := by
  have he : projection a (0:H) = rankOne a := by
    apply ContinuousLinearMap.ext
    intro x
    rw [projection_apply,smul_zero,add_zero]
    rfl
  rw [← he,← coupled_right v a 0 r s]
  apply ContinuousLinearMap.ext
  intro x
  rfl

theorem addResidual_cross (hv : ‖v‖ = 1) (a : H) (r s : ℝ) (B : H →L[ℂ] H) :
    addResidual v a r s B (pair v 0) true = ((r*s:ℝ):ℂ) • a := by
  change (coupled v a 0 r s (pair v 0) + pair 0 (B 0)) true = _
  rw [PiLp.add_apply,snd,map_zero,add_zero,coupled_cross hv]

theorem addResidual_program [CompleteSpace H] (b : HilbertBasis ι ℂ H)
    (hv : ‖v‖ = 1) (hV : ∀ x, V x = z • x) (he : U a = z • a)
    {R B : H →L[ℂ] H} (hR : BranchState U R)
    (hb : ∀ x y, ⟪B x,y⟫ = ⟪x,B y⟫) (hp : ∀ x, 0 ≤ (⟪x,B x⟫).re)
    (hu : ∀ x, U (B x) = B (U x)) {r s : ℝ}
    (hr : r^2 = 1-p) (hs : ((s^2:ℝ):ℂ) • rankOne a + B = (p:ℂ) • R) :
    ProgramState b V U p (addResidual v a r s B) := by
  have hz : U (0:H) = z • 0 := by rw [map_zero,smul_zero]
  have hl := addResidual_left v a r s B
  rw [hr] at hl
  have ht := (addResidual_right v a r s B).trans hs
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x y
    have h : ⟪diagJoint 0 B x,y⟫ = ⟪x,diagJoint 0 B y⟫ := by
      change ⟪pair 0 (B (x true)),y⟫ = ⟪x,pair 0 (B (y true))⟫
      rw [inner_split,inner_split,fst,snd,fst,snd,inner_zero_left,inner_zero_right,hb]
    simp only [addResidual,ContinuousLinearMap.add_apply,inner_add_left,inner_add_right,
      coupled,projection_symm,h]
  · intro x
    have h : 0 ≤ (⟪x,diagJoint 0 B x⟫).re := by
      change 0 ≤ (⟪x,pair 0 (B (x true))⟫).re
      rw [inner_split,fst,snd,inner_zero_right,zero_add]
      exact hp _
    rw [addResidual,ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re]
    exact add_nonneg (projection_positive _ _ _) h
  · simp only [hl,ContinuousLinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul]
    simpa only [mul_one] using (((density_iff b).mpr (normal_pure hv)).2.2).mul_left (1-p)
  · simp only [ht,ContinuousLinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul]
    simpa only [mul_one] using (((density_iff b).mpr hR.1).2.2).mul_left p
  · intro x
    have h : controlled V U (diagJoint 0 B x) = diagJoint 0 B (controlled V U x) := by
      change pair (V 0) (U (B (x true))) = pair 0 (B (U (x true)))
      rw [map_zero,hu]
    rw [addResidual,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,map_add,
      coupled_fixed hV he hz,h]

#print axioms addResidual_left
#print axioms addResidual_right
#print axioms addResidual_cross
#print axioms addResidual_program
end Detector.Marginal
