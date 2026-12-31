import SharedPhaseResidual

/-! Two realizations of prescribed diagonal blocks whenever the scalar
off-branch phase occurs with positive mass in the on-branch mixture. -/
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

theorem remove_phase_nonneg (J : Finset ℂ) (e : ℂ → H) (t : ℂ → ℝ)
    (ht : ∀ i ∈ J, 0 < t i) (hz : z ∈ J) (hp : 0 < p) (x : H) :
    let T := ∑ i ∈ J, (t i:ℂ) • rankOne (e i)
    0 ≤ (⟪x,((p:ℂ) • T - ((p*t z:ℝ):ℂ) • rankOne (e z)) x⟫).re := by
  intro T
  have h : t z * (⟪x,rankOne (e z) x⟫).re ≤ (⟪x,T x⟫).re := by
    unfold T
    rw [ContinuousLinearMap.sum_apply,inner_sum,Complex.re_sum]
    simp only [ContinuousLinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul]
    apply Finset.single_le_sum _ hz
    intro i hi
    rw [pure_test]
    exact mul_nonneg (ht i hi).le (sq_nonneg _)
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,inner_sub_right,
    inner_smul_right,Complex.sub_re,Complex.re_ofReal_mul,mul_assoc]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left h hp.le)

theorem shared_phase [CompleteSpace H] (b : HilbertBasis ι ℂ H)
    (hv : ‖v‖ = 1) (hV : ∀ x, V x = z • x)
    (J : Finset ℂ) (e : ℂ → H) (t : ℂ → ℝ)
    (hn : ∀ i ∈ J, ‖e i‖ = 1) (he : ∀ i ∈ J, U (e i) = i • e i)
    (ht : ∀ i ∈ J, 0 < t i) (hs : ∑ i ∈ J, t i = 1)
    (hz : z ∈ J) (hp : 0 < p) (hq : p < 1) :
    ∃ σ τ, ProgramState b V U p σ ∧ ProgramState b V U p τ ∧ σ ≠ τ ∧
      LeftBlock σ = ((1-p:ℝ):ℂ) • rankOne v ∧
      LeftBlock τ = ((1-p:ℝ):ℂ) • rankOne v ∧
      RightBlock σ = (p:ℂ) • (∑ i ∈ J, (t i:ℂ) • rankOne (e i)) ∧
      RightBlock τ = (p:ℂ) • (∑ i ∈ J, (t i:ℂ) • rankOne (e i)) := by
  let T := ∑ i ∈ J, (t i:ℂ) • rankOne (e i)
  let B := (p:ℂ) • T - ((p*t z:ℝ):ℂ) • rankOne (e z)
  have hT : BranchState U T := phase_normal J e t hn he ht hs
  have hb (x y : H) : ⟪B x,y⟫ = ⟪x,B y⟫ := by
    simp only [B,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,hT.1.1,(normal_pure (hn z hz)).1]
  have hpos (x : H) : 0 ≤ (⟪x,B x⟫).re := remove_phase_nonneg J e t ht hz hp x
  have hu (x : H) : U (B x) = B (U x) := by
    simp only [B,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      map_sub,map_smul,hT.2,phase_pure (he z hz)]
  let r := Real.sqrt (1-p)
  let s := Real.sqrt (p*t z)
  have hr : r^2 = 1-p := Real.sq_sqrt (by linarith)
  have hs' : s^2 = p*t z := Real.sq_sqrt (mul_pos hp (ht z hz)).le
  have hr' : (-r)^2 = 1-p := by rw [neg_sq,hr]
  have eq : ((s^2:ℝ):ℂ) • rankOne (e z) + B = (p:ℂ) • T := by
    rw [hs']
    exact add_sub_cancel _ _
  have hσ := addResidual_program b hv hV (he z hz) hT hb hpos hu hr eq
  have hτ := addResidual_program b hv hV (he z hz) hT hb hpos hu hr' eq
  refine ⟨_,_,hσ,hτ,?_,by rw [addResidual_left,hr],by rw [addResidual_left,hr'],
    (addResidual_right _ _ _ _ _).trans eq,(addResidual_right _ _ _ _ _).trans eq⟩
  intro hh
  have heq := congrArg (fun A : Joint H →L[ℂ] Joint H => A (pair v 0) true) hh
  dsimp only at heq
  rw [addResidual_cross hv,addResidual_cross hv] at heq
  have ha : e z ≠ 0 := norm_ne_zero_iff.mp (by rw [hn z hz]; exact one_ne_zero)
  have hh' := Complex.ofReal_injective ((smul_left_injective ℂ ha) heq)
  have hpos' : 0 < r*s :=
    mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (mul_pos hp (ht z hz)))
  linarith

#print axioms remove_phase_nonneg
#print axioms shared_phase
end Detector.Marginal
