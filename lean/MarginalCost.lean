import Population
import MarginalTrial
import FockControl

/-! Optimize over normalized diagonal blocks of a two-program controller.
The manuscript proves equivalence to the joint problem by block compression. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace Detector.Marginal
open Detector.Return Trial Detector.Resonant
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a b ψ : H} {p : ℝ} {ρ τ : H →L[ℂ] H}
    {U : H ≃ₗᵢ[ℂ] H} {z w : ℂ}

theorem on_test [CompleteSpace H] (hs : NormalState τ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ho : ⟪a,b⟫ = 0)
    (he : U a = z • a) (hf : U b = w • b) (hne : z ≠ w)
    (ht : ∀ v, U (τ v) = τ (U v)) :
    (⟪plus a b,τ (plus a b)⟫).re ≤ 1/2 := by
  have hx := PhaseWitness.cross_zero ha he hf hne ht
  have hy := PhaseWitness.cross_zero hb hf he hne.symm ht
  have hs' : (⟪a+b,τ (a+b)⟫).re ≤ 1 := by
    rw [map_add,inner_add_left,inner_add_right,inner_add_right,hx,hy,add_zero,zero_add,
      Complex.add_re]
    exact pair_test hs ha hb ho
  have hz : ⟪a+b,τ (a+b)⟫ = 2 * ⟪plus a b,τ (plus a b)⟫ := by
    rw [← scaled_plus a b,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
      ← mul_assoc,← sq,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [hz,two_mul,Complex.add_re] at hs'
  linarith

def attainable (ψ : H) (U : H ≃ₗᵢ[ℂ] H) (p : ℝ) : Set ℝ :=
  {d | ∃ ρ τ : H →L[ℂ] H, NormalState ρ ∧ NormalState τ ∧
    (∀ v, U (τ v) = τ (U v)) ∧ d = singularNorm (rankOne ψ - mix p ρ τ)/2}

def cost (ψ : H) (U : H ≃ₗᵢ[ℂ] H) (p : ℝ) : ℝ := sInf (attainable ψ U p)

variable [CompleteSpace H]

theorem tradeoff (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ho : ⟪a,b⟫ = 0) (hψ : ‖ψ‖ = 1)
    (he : U a = z • a) (hf : U b = w • b) (hne : z ≠ w) :
    (attainable ψ U p).Nonempty ∧
    p/2 - ‖a+b-(Real.sqrt 2 : ℂ) • ψ‖^2/2 ≤ cost ψ U p ∧
    cost ψ U p ≤ p/2 + p*(‖a+b-(Real.sqrt 2 : ℂ) • ψ‖^2/2) := by
  have ht : singularNorm (rankOne ψ - mix p (rankOne ψ) (mixture a b))/2 ∈
      attainable ψ U p :=
    ⟨_,_,normal_pure hψ,normal_trial ha hb,mixture_fixed he hf,rfl⟩
  have hl : p/2 - ‖a+b-(Real.sqrt 2 : ℂ) • ψ‖^2/2 ∈ lowerBounds (attainable ψ U p) := by
    rintro _ ⟨ρ,τ,hr,hs,hu,rfl⟩
    rw [singular_distance hψ (normal_mix hp hp' hr hs),mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    have hv := (orthonormal_pair ha hb ho).1
    have hd := (le_abs_self _).trans (test_le ψ (mix p ρ τ) (plus a b) hv.le)
    rw [mix_re] at hd
    have h₀ := mul_le_mul_of_nonneg_left (one_test hr hv) (sub_nonneg.mpr hp')
    have h₁ := mul_le_mul_of_nonneg_left (on_test hs ha hb ho he hf hne hu) hp
    linarith only [hd,h₀,h₁,approx_test ha hb ho hψ]
  exact ⟨⟨_,ht⟩,le_csInf ⟨_,ht⟩ hl,
    (csInf_le ⟨_,hl⟩ ht).trans (trial_bound hp hp' ha hb ho hψ)⟩

theorem balanced (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ho : ⟪a,b⟫ = 0)
    (he : U a = z • a) (hf : U b = w • b) (hne : z ≠ w) :
    cost (plus a b) U p = p/2 := by
  obtain ⟨_,hl,hu⟩ := tradeoff hp hp' ha hb ho (orthonormal_pair ha hb ho).1 he hf hne
  rw [scaled_plus,sub_self,norm_zero] at hl hu
  linarith

#print axioms on_test
#print axioms tradeoff
#print axioms balanced

theorem uniform_cost {W : ℝ → H ≃ₗᵢ[ℂ] H} (hψ : ‖ψ‖ = 1) (h : SplitPair ψ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ c in 𝓝[≠] (0:ℝ), ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      (attainable ψ (W c) p).Nonempty ∧ |cost ψ (W c) p - p/2| ≤ C*c^2 := by
  obtain ⟨K,hK⟩ := h
  refine ⟨K^2/2,by positivity,?_⟩
  filter_upwards [hK] with c hc
  intro p hp hp'
  obtain ⟨x,y,z,w,hx,hy,ho,he,hf,hne,hr⟩ := hc
  obtain ⟨hu,hl,ht⟩ := tradeoff hp hp' hx hy ho hψ he hf hne
  have hs := pow_le_pow_left₀ (norm_nonneg _) hr 2
  rw [mul_pow,sq_abs] at hs
  have hh := mul_le_of_le_one_left
    (show 0 ≤ ‖x+y-(Real.sqrt 2 : ℂ) • ψ‖^2/2 by positivity) hp'
  refine ⟨hu,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith only [hl,ht,hs,hh]

open Detector.Boson Detector.Boson.Graph Detector.Boson.Smear
theorem fock_cost {T a : ℝ} {q : ℕ} (f : Smear a)
    (hT : 0 < T) (hq : 0 < q) (ha : 0 < a) (haq : a < T/(4*q)) :
    let d := f.modes hT referenceAxis_unit
    let ψ := (d.field.probe 0 q).e
    let U := fun c => group d q hT c T
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ c in 𝓝[≠] (0:ℝ), ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      (attainable ψ (U c) p).Nonempty ∧ |cost ψ (U c) p - p/2| ≤ C*c^2 := by
  let d := f.modes hT referenceAxis_unit
  have hn := (d.field.probe 0 q).en
  obtain ⟨W,hW,_,_,hr,_,_⟩ := f.theorem41_and_42 hT hq ha haq
  obtain ⟨β,hβ,ho,hc⟩ := physical_continuation d q hT hq (Real.sqrt_pos.mp hr) hW
  have hp : (-1:ℂ)^q ≠ 0 := by simp
  apply uniform_cost hn
  obtain ⟨K,hK⟩ := split_of_branches hT hr hp (branches_of_block hT hr hp hn hβ ho hc)
  refine ⟨K,?_⟩
  filter_upwards [hK] with c h
  obtain ⟨x,y,z,w,hx,hy,hxy,hzx,hwy,hnz,he⟩ := h
  refine ⟨x,y,(-1:ℂ)^q*z,(-1:ℂ)^q*w,hx,hy,hxy,?_,?_,
    fun h => hnz (mul_left_cancel₀ hp h),he⟩
  · exact (period_all d q hT c (hW c) x).trans (by rw [hzx,smul_smul])
  · exact (period_all d q hT c (hW c) y).trans (by rw [hwy,smul_smul])

#print axioms uniform_cost
#print axioms fock_cost
end Detector.Marginal
