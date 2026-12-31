import Autonomous42

/-! Normalized diagonal blocks and the trace distance of their data marginal. -/
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Marginal
open Detector.Return Trial Detector.Resonant
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a b ψ : H} {p : ℝ} {ρ τ : H →L[ℂ] H}

def mix (p : ℝ) (ρ τ : H →L[ℂ] H) : H →L[ℂ] H :=
  ((1-p:ℝ):ℂ) • ρ + (p:ℂ) • τ

theorem mix_re (p : ℝ) (ρ τ : H →L[ℂ] H) (v : H) :
    (⟪v,mix p ρ τ v⟫).re = (1-p)*(⟪v,ρ v⟫).re + p*(⟪v,τ v⟫).re := by
  simp only [mix, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    inner_add_right,inner_smul_right,Complex.add_re,Complex.re_ofReal_mul]

theorem normal_mix [CompleteSpace H] (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : NormalState ρ) (ht : NormalState τ) :
    NormalState (mix p ρ τ) := by
  obtain ⟨_,e,_⟩ := exists_hilbertBasis ℂ H
  obtain ⟨er,pr,tr⟩ := (density_iff e).mpr hr
  obtain ⟨et,pt,tt⟩ := (density_iff e).mpr ht
  apply (density_iff e).mp
  refine ⟨?_,?_,?_⟩
  · intro x y
    simp only [mix,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal,er,et]
  · intro v
    rw [mix_re]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp') (pr v)) (mul_nonneg hp (pt v))
  · simp only [mix_re]
    simpa using (tr.mul_left (1-p)).add (tt.mul_left p)

theorem normal_pure (hψ : ‖ψ‖ = 1) : NormalState (rankOne ψ) := by
  refine ⟨?_,Unit,inferInstance,fun _ => 1,fun _ => ψ,fun _ => by norm_num,
    by simp,fun _ => hψ,?_⟩
  · intro x y
    change ⟪⟪ψ,x⟫ • ψ,y⟫ = ⟪x,⟪ψ,y⟫ • ψ⟫
    rw [inner_smul_left,inner_smul_right,inner_conj_symm,mul_comm]
  · intro x
    simp [rankOne]

theorem pure_test (ψ v : H) : (⟪v,rankOne ψ v⟫).re = ‖⟪ψ,v⟫‖^2 := by
  change (⟪v,⟪ψ,v⟫ • ψ⟫).re = _
  rw [inner_smul_right,← inner_conj_symm v ψ,Complex.mul_conj,Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]

theorem scaled_plus (a b : H) : (Real.sqrt 2 : ℂ) • plus a b = a + b :=
  smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne') _

theorem approx_test (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ho : ⟪a,b⟫ = 0) (hψ : ‖ψ‖ = 1) :
    1 - ‖a+b-(Real.sqrt 2 : ℂ) • ψ‖^2/2 ≤ ‖⟪ψ,plus a b⟫‖^2 := by
  have hφ := (orthonormal_pair ha hb ho).1
  have hs : ‖a+b-(Real.sqrt 2 : ℂ) • ψ‖^2 = 2*‖ψ-plus a b‖^2 := by
    rw [← scaled_plus a b,← smul_sub,norm_smul,mul_pow,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),norm_sub_rev]
  rw [hs,norm_sub_sq (𝕜 := ℂ),hψ,hφ]
  nlinarith [RCLike.re_le_norm ⟪ψ,plus a b⟫,sq_nonneg (1-‖⟪ψ,plus a b⟫‖)]

theorem trial_bound [CompleteSpace H] (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ho : ⟪a,b⟫ = 0) (hψ : ‖ψ‖ = 1) :
    singularNorm (rankOne ψ - mix p (rankOne ψ) (mixture a b)) / 2 ≤
      p/2 + p*(‖a+b-(Real.sqrt 2 : ℂ) • ψ‖^2/2) := by
  have ht := normal_mix hp hp' (normal_pure hψ) (normal_trial ha hb)
  rw [singular_distance hψ ht,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply Detector.Return.distance_le
  intro v hv
  rw [mix_re,pure_test,show ∀ x y : ℝ, x - ((1-p)*x + p*y) = p*(x-y) by intros; ring,
    abs_mul,abs_of_nonneg hp]
  have he := residual_sq ha hb ho hψ
  have hf := sum_bound ha hb ho hψ
  have hu : ‖ψ - projection a b ψ‖^2 ≤ ‖a+b-(Real.sqrt 2 : ℂ) • ψ‖^2/2 := by
    nlinarith [sq_nonneg (‖⟪a,ψ⟫‖ - ‖⟪b,ψ⟫‖)]
  apply (mul_le_mul_of_nonneg_left (upper_bound ha hb ho hψ v hv) hp).trans
  linarith [mul_le_mul_of_nonneg_left hu hp]

#print axioms normal_mix
#print axioms normal_pure
#print axioms approx_test
#print axioms trial_bound
end Detector.Marginal
