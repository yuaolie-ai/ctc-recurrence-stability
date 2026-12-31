import IndependentPreparation
import RelativeCostProjection

/-! The preparation bound informative even for small activation probability. -/
open scoped ComplexInnerProductSpace
open Filter Topology
noncomputable section
namespace Detector.Marginal
open Detector.Return Detector.Trial Detector.Resonant
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {a b ψ : H} {p : ℝ} {τ : H →L[ℂ] H}
  {V U : H ≃ₗᵢ[ℂ] H} {z w u : ℂ}
set_option maxHeartbeats 1000000

theorem on_relative (hτ : NormalState τ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ho : ⟪a,b⟫ = 0) (hψ : ‖ψ‖ = 1)
    (he : U a = z • a) (hf : U b = w • b) (hne : z ≠ w)
    (ht : ∀ v, U (τ v) = τ (U v)) :
    (⟪ψ,τ ψ⟫).re ≤ 1/2 + ‖a+b - (Real.sqrt 2 : ℂ) • ψ‖ / Real.sqrt 2 := by
  have hl := (state_variation ψ (plus a b) hτ).trans
    (plus_distance ha hb ho hψ)
  linarith only [hl,on_test hτ ha hb ho he hf hne ht]

theorem relative_cost (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ho : ⟪a,b⟫ = 0) (hψ : ‖ψ‖ = 1)
    (he : U a = z • a) (hf : U b = w • b) (hne : z ≠ w) :
    p * max (1/2 - ‖a+b - (Real.sqrt 2 : ℂ) • ψ‖ / Real.sqrt 2) 0 ≤ cost ψ U p := by
  apply le_csInf (tradeoff hp hp' ha hb ho hψ he hf hne).1
  rintro _ ⟨ρ,τ,hr,hs,hu,rfl⟩
  rw [singular_distance hψ (normal_mix hp hp' hr hs),
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),mul_max_of_nonneg _ _ hp,mul_zero]
  have ht := test_le ψ (mix p ρ τ) ψ hψ.le
  refine max_le ?_ ((abs_nonneg _).trans ht)
  have hd := (le_abs_self _).trans ht
  rw [inner_self_eq_norm_sq_to_K,hψ,mix_re] at hd
  simp only [RCLike.ofReal_one,one_pow,norm_one] at hd
  have h₀ := mul_le_mul_of_nonneg_left (one_test hr hψ) (sub_nonneg.mpr hp')
  have h₁ := mul_le_mul_of_nonneg_left (on_relative hs ha hb ho hψ he hf hne hu) hp
  linarith only [h₀,h₁,hd]

theorem joint_relative {ι : Type*} (e : HilbertBasis ι ℂ H)
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ho : ⟪a,b⟫ = 0) (hψ : ‖ψ‖ = 1)
    (hV : ∀ x, V x = u • x)
    (he : U a = z • a) (hf : U b = w • b) (hne : z ≠ w) :
    p * max (1/2 - ‖a+b - (Real.sqrt 2 : ℂ) • ψ‖ / Real.sqrt 2) 0 ≤
      sInf (jointCosts e V U ψ p) := by
  have hu : ∃ τ, BranchState U τ := ⟨mixture a b,normal_trial ha hb,mixture_fixed he hf⟩
  have eq : jointCosts e V U ψ p = attainable ψ U p := joint_costs_eq e hV hu hp hp' ψ
  rw [eq]
  exact relative_cost hp hp' ha hb ho hψ he hf hne

#print axioms on_relative
#print axioms relative_cost
#print axioms joint_relative
end Detector.Marginal
