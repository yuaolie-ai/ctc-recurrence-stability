import ProgramCoherence

/-! Two compatible states with the same diagonal blocks. A sum of two
positive rank-one operators implements the coherence without a Schur
complement or a bounded inverse of either diagonal compression. -/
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

def coupled (ψ a b : H) (r s : ℝ) : Joint H →L[ℂ] Joint H :=
  projection (pair ((r:ℂ) • ψ) ((s:ℂ) • a)) (pair 0 ((s:ℂ) • b))

theorem coupled_left (ψ a b : H) (r s : ℝ) :
    LeftBlock (coupled ψ a b r s) = ((r^2:ℝ):ℂ) • rankOne ψ := by
  apply ContinuousLinearMap.ext
  intro x
  change coupled ψ a b r s (pair x 0) false = ((r^2:ℝ):ℂ) • (⟪ψ,x⟫ • ψ)
  simp only [coupled,projection_apply,inner_split,fst,snd,inner_smul_left,Complex.conj_ofReal,
    inner_zero_right,inner_zero_left,add_zero,mul_zero,zero_smul,
    PiLp.zero_apply,PiLp.add_apply,PiLp.smul_apply,Complex.ofReal_pow]
  module

theorem coupled_right (ψ a b : H) (r s : ℝ) :
    RightBlock (coupled ψ a b r s) = ((s^2:ℝ):ℂ) • projection a b := by
  apply ContinuousLinearMap.ext
  intro x
  change coupled ψ a b r s (pair 0 x) true = ((s^2:ℝ):ℂ) • projection a b x
  simp only [coupled,projection_apply,inner_split,fst,snd,inner_smul_left,Complex.conj_ofReal,
    inner_zero_right,inner_zero_left,zero_add,mul_zero,zero_smul,
    PiLp.zero_apply,PiLp.add_apply,PiLp.smul_apply,Complex.ofReal_pow]
  module

theorem coupled_cross (hψ : ‖ψ‖ = 1) (a b : H) (r s : ℝ) :
    coupled ψ a b r s (pair ψ 0) true = ((r*s:ℝ):ℂ) • a := by
  simp only [coupled,projection_apply,inner_split,fst,snd,inner_smul_left,Complex.conj_ofReal,
    inner_zero_right,inner_zero_left,add_zero,mul_zero,zero_smul,
    PiLp.zero_apply,PiLp.add_apply,PiLp.smul_apply,Complex.ofReal_mul,inner_self_eq_norm_sq_to_K,hψ,
    RCLike.ofReal_one,one_pow,mul_one,smul_smul]

theorem projection_positive (x y v : H) : 0 ≤ (⟪v,projection x y v⟫).re := by
  rw [projection_apply,inner_add_right,Complex.add_re]
  change 0 ≤ (⟪v,rankOne x v⟫).re + (⟪v,rankOne y v⟫).re
  rw [pure_test,pure_test]
  positivity

theorem coupled_fixed (hv : ∀ x, V x = z • x) (he : U a = z • a)
    (hf : U b = w • b) (ψ : H) (r s : ℝ) (x : Joint H) :
    controlled V U (coupled ψ a b r s x) = coupled ψ a b r s (controlled V U x) := by
  have hi : controlled V U (pair ((r:ℂ) • ψ) ((s:ℂ) • a)) =
      z • pair ((r:ℂ) • ψ) ((s:ℂ) • a) := by
    change pair (V _) (U _) = _
    rw [fst,snd,pair_scale,hv,map_smul,he,smul_comm (s:ℂ) z]
  have hj : controlled V U (pair 0 ((s:ℂ) • b)) = w • pair 0 ((s:ℂ) • b) := by
    change pair (V _) (U _) = _
    rw [fst,snd,pair_scale,map_zero,smul_zero,map_smul,hf,smul_comm (s:ℂ) w]
  have hh := mixture_fixed hi hj x
  rw [mixture_apply,mixture_apply,map_smul] at hh
  exact smul_right_injective (Joint H) (show ((1/2:ℝ):ℂ) ≠ 0 by norm_num) hh

theorem coupled_program [CompleteSpace H] (e : HilbertBasis ι ℂ H)
    (hv : ∀ x, V x = z • x) (he : U a = z • a) (hf : U b = w • b)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hψ : ‖ψ‖ = 1)
    {r s : ℝ} (hr : r^2 = 1-p) (hs : s^2 = p/2) :
    ProgramState e V U p (coupled ψ a b r s) ∧
    dataMargin (coupled ψ a b r s) = mix p (rankOne ψ) (mixture a b) := by
  have hl := coupled_left ψ a b r s
  rw [hr] at hl
  have ht : RightBlock (coupled ψ a b r s) = (p:ℂ) • mixture a b := by
    rw [coupled_right,hs,mixture,smul_smul,← Complex.ofReal_mul,mul_one_div]
  refine ⟨⟨projection_symm _ _,projection_positive _ _,?_,?_,
    coupled_fixed hv he hf ψ r s⟩,by rw [dataMargin,hl,ht,mix]⟩
  · simp only [hl,ContinuousLinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul]
    simpa only [mul_one] using (((density_iff e).mpr (normal_pure hψ)).2.2).mul_left (1-p)
  · simp only [ht,ContinuousLinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul]
    simpa only [mul_one] using (((density_iff e).mpr (normal_trial ha hb)).2.2).mul_left p

#print axioms coupled_left
#print axioms coupled_right
#print axioms coupled_cross
#print axioms projection_positive
#print axioms coupled_fixed
#print axioms coupled_program
end Detector.Marginal
