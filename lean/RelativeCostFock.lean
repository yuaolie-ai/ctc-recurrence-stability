import RelativeCost

/-! Joint Fock bounds uniform in the entire program interval. -/
open scoped ComplexInnerProductSpace
open Filter Topology
noncomputable section
namespace Detector.Marginal
open Detector.Return Detector.Trial Detector.Resonant
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ψ : H} {V : H ≃ₗᵢ[ℂ] H} {u : ℂ}
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

theorem uniform_relative {ι : Type*} (e : HilbertBasis ι ℂ H)
    {W : ℝ → H ≃ₗᵢ[ℂ] H} (hψ : ‖ψ‖ = 1) (hV : ∀ x, V x = u • x) (h : SplitPair ψ W) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ c in 𝓝[≠] (0:ℝ), ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      (jointCosts e V (W c) ψ p).Nonempty ∧
      p * (1/2 - A*|c|) ≤ sInf (jointCosts e V (W c) ψ p) ∧
      sInf (jointCosts e V (W c) ψ p) ≤ p * (1/2 + B*c^2) := by
  obtain ⟨K,hK⟩ := h
  refine ⟨|K|/Real.sqrt 2,K^2/2,by positivity,by positivity,?_⟩
  filter_upwards [hK] with c hc
  intro p hp hp'
  obtain ⟨a,b,z,w,ha,hb,ho,he,hf,hne,hr⟩ := hc
  have hu : ∃ τ, BranchState (W c) τ := ⟨mixture a b,normal_trial ha hb,mixture_fixed he hf⟩
  have eq : jointCosts e V (W c) ψ p = attainable ψ (W c) p := joint_costs_eq e hV hu hp hp' ψ
  rw [eq]
  obtain ⟨hn,_,ht⟩ := tradeoff hp hp' ha hb ho hψ he hf hne
  refine ⟨hn,?_,?_⟩
  · apply le_trans _ (relative_cost hp hp' ha hb ho hψ he hf hne)
    apply mul_le_mul_of_nonneg_left _ hp
    apply le_trans _ (le_max_left _ _)
    apply sub_le_sub_left
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact hr.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))
  · apply le_trans ht
    have hs := pow_le_pow_left₀ (norm_nonneg _) hr 2
    rw [mul_pow,sq_abs] at hs
    linarith only [mul_le_mul_of_nonneg_left hs hp]

open Detector.Boson Detector.Boson.Graph Detector.Boson.Smear
theorem fock_relative {T a : ℝ} {q : ℕ} (f : Smear a)
    (hT : 0 < T) (hq : 0 < q) (ha : 0 < a) (haq : a < T/(4*q))
    {κ : Type*} (e : HilbertBasis κ ℂ (Joint F)) :
    let d := f.modes hT referenceAxis_unit
    let ψ := (d.field.probe 0 q).e
    let V := group d q hT 0 T
    let U := fun c => group d q hT c T
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ c in 𝓝[≠] (0:ℝ), ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      (jointCosts e V (U c) ψ p).Nonempty ∧
      p * (1/2 - A*|c|) ≤ sInf (jointCosts e V (U c) ψ p) ∧
      sInf (jointCosts e V (U c) ψ p) ≤ p * (1/2 + B*c^2) := by
  let d := f.modes hT referenceAxis_unit
  have hn := (d.field.probe 0 q).en
  obtain ⟨W,hW,_,_,hr,_,_⟩ := f.theorem41_and_42 hT hq ha haq
  obtain ⟨β,hβ,ho,hc⟩ := physical_continuation d q hT hq (Real.sqrt_pos.mp hr) hW
  have hp : (-1:ℂ)^q ≠ 0 := by simp
  have hv (x : Joint F) : group d q hT 0 T x = (-1:ℂ)^q • x :=
    (free_group d q hT T x).trans (freeJoint_closes hT q x)
  apply uniform_relative e hn hv
  obtain ⟨K,hK⟩ := split_of_branches hT hr hp (branches_of_block hT hr hp hn hβ ho hc)
  refine ⟨K,?_⟩
  filter_upwards [hK] with c h
  obtain ⟨x,y,z,w,hx,hy,hxy,hzx,hwy,hnz,he⟩ := h
  refine ⟨x,y,(-1:ℂ)^q*z,(-1:ℂ)^q*w,hx,hy,hxy,?_,?_,
    fun h => hnz (mul_left_cancel₀ hp h),he⟩
  · exact (period_all d q hT c (hW c) x).trans (by rw [hzx,smul_smul])
  · exact (period_all d q hT c (hW c) y).trans (by rw [hwy,smul_smul])

/-- Uniform ratio limit. No positive lower bound on p is needed. -/
theorem fock_ratio {T a : ℝ} {q : ℕ} (f : Smear a)
    (hT : 0 < T) (hq : 0 < q) (ha : 0 < a) (haq : a < T/(4*q))
    {κ : Type*} (e : HilbertBasis κ ℂ (Joint F)) :
    let d := f.modes hT referenceAxis_unit
    let ψ := (d.field.probe 0 q).e
    let V := group d q hT 0 T
    let U := fun c => group d q hT c T
    ∀ ε : ℝ, 0 < ε → ∀ᶠ c in 𝓝[≠] (0:ℝ), ∀ p : ℝ, 0 < p → p ≤ 1 →
      |sInf (jointCosts e V (U c) ψ p)/p - 1/2| < ε := by
  intro d ψ V U ε hε
  obtain ⟨A,B,_,_,hh⟩ := fock_relative f hT hq ha haq e
  have hl : ∀ᶠ c in 𝓝[≠] (0:ℝ), A * |c| < ε := by
    have h : Continuous (fun c : ℝ => A * |c|) := by fun_prop
    exact (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa using hε))
  have hu : ∀ᶠ c in 𝓝[≠] (0:ℝ), B * c^2 < ε := by
    have h : Continuous (fun c : ℝ => B * c^2) := by fun_prop
    exact (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa using hε))
  filter_upwards [hh,hl,hu] with c hc hl' hu'
  intro p hp hp'
  obtain ⟨_,h₀,h₁⟩ := hc p hp.le hp'
  have hL : 1/2 - A*|c| ≤ sInf (jointCosts e V (U c) ψ p)/p :=
    (le_div_iff₀ hp).mpr (by rw [mul_comm]; exact h₀)
  have hR : sInf (jointCosts e V (U c) ψ p)/p ≤ 1/2 + B*c^2 :=
    (div_le_iff₀ hp).mpr (by rw [mul_comm]; exact h₁)
  rw [abs_lt]
  constructor <;> linarith only [hl',hu',hL,hR]

#print axioms uniform_relative
#print axioms fock_relative
#print axioms fock_ratio
end Detector.Marginal
