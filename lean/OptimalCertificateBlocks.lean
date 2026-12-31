import OptimalRay

/-! Strengthening of BlockPreparation.compress_program. We retain the individual
block equalities before adding them to form the data marginal. The normalization
argument from BlockPreparation also covers a branch of weight zero. -/
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
namespace Detector.Marginal
open Detector.Return Detector.FieldCuts Detector.Autonomy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι : Type*} (b : HilbertBasis ι ℂ H) {p : ℝ}
  {V U : H ≃ₗᵢ[ℂ] H} {A B ρ τ : H →L[ℂ] H} {σ : Joint H →L[ℂ] Joint H}

private theorem zero_weight [CompleteSpace H]
    (hs : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫) (hn : ∀ x, 0 ≤ (⟪x,A x⟫).re)
    (ht : HasSum (fun i => (⟪b i,A (b i)⟫).re) 0) : A = 0 := by
  obtain ⟨R,hR,hr⟩ := operator_root A hs hn
  have hk (i : ι) : R (b i) = 0 := by
    have he := le_antisymm ((ht.summable.le_tsum i (fun j _ => hn (b j))).trans_eq ht.tsum_eq)
      (hn (b i))
    rw [← hr,← hR] at he
    have hz : ‖R (b i)‖^2 = 0 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).trans he
    simpa using hz
  apply ContinuousLinearMap.ext
  intro x
  rw [← hr]
  have hz : R x = 0 := by
    have hh := R.hasSum (b.hasSum_repr x)
    simp only [map_smul,hk,smul_zero] at hh
    exact hh.unique hasSum_zero
  rw [hz,map_zero]
  rfl

private theorem split_weight [CompleteSpace H] (hp : 0 ≤ p)
    (hex : ∃ ρ, BranchState V ρ)
    (hs : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫) (hn : ∀ x, 0 ≤ (⟪x,A x⟫).re)
    (ht : HasSum (fun i => (⟪b i,A (b i)⟫).re) p)
    (hc : ∀ x, V (A x) = A (V x)) :
    ∃ ρ, BranchState V ρ ∧ A = (p:ℂ) • ρ := by
  rcases hp.eq_or_lt with h|h
  · subst p
    obtain ⟨ρ,hρ⟩ := hex
    exact ⟨ρ,hρ,by rw [zero_weight b hs hn ht,Complex.ofReal_zero,zero_smul]⟩
  refine ⟨((p⁻¹:ℝ):ℂ) • A,⟨(density_iff b).mp ⟨?_,?_,?_⟩,?_⟩,?_⟩
  · intro x y
    simp only [ContinuousLinearMap.smul_apply,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,hs]
  · intro x
    rw [ContinuousLinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul]
    exact mul_nonneg (inv_nonneg.mpr hp) (hn x)
  · simp only [ContinuousLinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul]
    simpa only [inv_mul_cancel₀ h.ne'] using ht.mul_left p⁻¹
  · intro x
    rw [ContinuousLinearMap.smul_apply,map_smul,hc,ContinuousLinearMap.smul_apply]
  · rw [Complex.ofReal_inv,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr h.ne')]

theorem compress_blocks [CompleteSpace H]
    (hv : ∃ ρ, BranchState V ρ) (hu : ∃ τ, BranchState U τ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hσ : ProgramState b V U p σ) :
    ∃ ρ τ, BranchState V ρ ∧ BranchState U τ ∧
      LeftBlock σ = ((1-p:ℝ):ℂ) • ρ ∧ RightBlock σ = (p:ℂ) • τ := by
  obtain ⟨hs,hn,hl,hr,hc⟩ := hσ
  have hL : ∃ ρ, BranchState V ρ ∧ LeftBlock σ = ((1-p:ℝ):ℂ) • ρ := by
    refine split_weight b (sub_nonneg.mpr hp') hv ?_ ?_ hl ?_
    · intro x y
      have h := hs (pair x 0) (pair y 0)
      simp only [inner_split,fst,snd,inner_zero_left,inner_zero_right,add_zero] at h
      exact h
    · intro x
      have h := hn (pair x 0)
      simp only [inner_split,fst,snd,inner_zero_left,add_zero] at h
      exact h
    · intro x
      have hw : controlled V U (pair x 0) = pair (V x) 0 := by
        change pair (V x) (U 0) = _
        rw [map_zero]
      have h := hc (pair x 0)
      rw [hw] at h
      exact congrArg (fun y : Joint H => y false) h
  have hR : ∃ τ, BranchState U τ ∧ RightBlock σ = (p:ℂ) • τ := by
    refine split_weight b hp hu ?_ ?_ hr ?_
    · intro x y
      have h := hs (pair 0 x) (pair 0 y)
      simp only [inner_split,fst,snd,inner_zero_left,inner_zero_right,zero_add] at h
      exact h
    · intro x
      have h := hn (pair 0 x)
      simp only [inner_split,fst,snd,inner_zero_left,zero_add] at h
      exact h
    · intro x
      have hw : controlled V U (pair 0 x) = pair 0 (U x) := by
        change pair (V 0) (U x) = _
        rw [map_zero]
      have h := hc (pair 0 x)
      rw [hw] at h
      exact congrArg (fun y : Joint H => y true) h
  obtain ⟨ρ,hρ,hA⟩ := hL
  obtain ⟨τ,hτ,hB⟩ := hR
  exact ⟨ρ,τ,hρ,hτ,hA,hB⟩

#print axioms compress_blocks
end Detector.Marginal
