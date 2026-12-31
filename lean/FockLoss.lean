import RelativeCostFock

/-! The discontinuity of the preparation problem and failure of independent
pairing, including settings whose probability tends to zero. -/
open Filter Topology
noncomputable section
namespace Detector.Marginal
open Detector.Return Detector.Trial Detector.Resonant
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type*} (e : HilbertBasis ι ℂ H) {ψ : H} {V U : H ≃ₗᵢ[ℂ] H} {u : ℂ} {p : ℝ}
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

private theorem pure_eq (hψ : ‖ψ‖ = 1) :
    singularNorm (rankOne ψ - rankOne ψ) / 2 = 0 := by
  rw [singular_distance hψ (normal_pure hψ),mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact le_antisymm (distance_le (fun v _ => by rw [pure_test,sub_self,abs_zero]))
    ((abs_nonneg _).trans (test_le _ _ 0 (by simp)))

theorem joint_lower_zero (V U : H ≃ₗᵢ[ℂ] H) (ψ : H) (p : ℝ) (hψ : ‖ψ‖ = 1)
    (hV : ∀ x, V x = u • x) (hU : ∃ τ, BranchState U τ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ∈ lowerBounds (jointCosts e V U ψ p) := by
  unfold jointCosts
  rw [joint_costs_eq e hV hU hp hp']
  rintro d ⟨ρ,τ,hr,ht,_,rfl⟩
  rw [singular_distance hψ (normal_mix hp hp' hr ht),mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact (abs_nonneg _).trans (test_le _ _ 0 (by simp))

theorem joint_free (hψ : ‖ψ‖ = 1) (hV : ∀ x, V x = u • x) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    IsLeast (jointCosts e V V ψ p) 0 := by
  have hv : BranchState V (rankOne ψ) :=
    ⟨normal_pure hψ,fun x => by rw [hV,hV,map_smul]⟩
  obtain ⟨σ,hs,he⟩ := realize_program e hp hp' hv hv
  rw [mix,← add_smul,← Complex.ofReal_add,sub_add_cancel,Complex.ofReal_one,one_smul] at he
  exact ⟨⟨σ,hs,by rw [he,pure_eq hψ]⟩,
    joint_lower_zero e V V ψ p hψ hV ⟨_,hv⟩ hp hp'⟩

theorem pure_choice (hψ : ‖ψ‖ = 1) (hV : ∀ x, V x = u • x)
    (hU : ∃ τ, BranchState U τ) :
    rankOne ψ ∈ choices e V U 0 := by
  obtain ⟨τ,hτ⟩ := hU
  have hv : BranchState V (rankOne ψ) :=
    ⟨normal_pure hψ,fun x => by rw [hV,hV,map_smul]⟩
  obtain ⟨σ,hs,he⟩ := realize_program e (le_refl 0) zero_le_one hv hτ
  exact ⟨σ,hs,by simpa [mix] using he⟩

open Detector.Boson Detector.Boson.Graph Detector.Boson.Smear
theorem loss_fock {T a : ℝ} {q : ℕ} (f : Smear a)
    (hT : 0 < T) (hq : 0 < q) (ha : 0 < a) (haq : a < T/(4*q))
    {κ : Type*} (b : HilbertBasis κ ℂ (Joint F)) :
    let d := f.modes hT referenceAxis_unit
    let ψ := (d.field.probe 0 q).e
    let V := group d q hT 0 T
    let U := fun c => group d q hT c T
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 → IsLeast (jointCosts b V (U 0) ψ p) 0) ∧
      ∀ᶠ c in 𝓝[≠] (0:ℝ), ¬ Independent b V (U c) ∧
        rankOne ψ ∈ choices b V (U c) 0 ∧
        ∀ p : ℝ, 0 < p → p ≤ 1 → (choices b V (U c) p).Nonempty ∧
          rankOne ψ ∉ choices b V (U c) p ∧ p/4 < sInf (jointCosts b V (U c) ψ p) := by
  intro d ψ V U
  have hn : ‖ψ‖ = 1 := (d.field.probe 0 q).en
  have hv (x : Joint F) : V x = (-1:ℂ)^q • x :=
    (free_group d q hT T x).trans (freeJoint_closes hT q x)
  refine ⟨fun p hp hp' => joint_free b hn hv hp hp',?_⟩
  obtain ⟨_,_,h₁⟩ := joint_fock f hT hq ha haq b
  obtain ⟨_,_,h₂⟩ := fock_cost f hT hq ha haq
  filter_upwards [h₁,h₂,fock_ratio f hT hq ha haq b (1/4) (by norm_num)] with c hc hτ hratio
  obtain ⟨_,_,τ,_,ht,he,_⟩ := (hτ 1 zero_le_one le_rfl).1
  have hu : ∃ τ, BranchState (U c) τ := ⟨τ,ht,he⟩
  have hzero := pure_choice b hn hv hu
  suffices h : ∀ p : ℝ, 0 < p → p ≤ 1 → (choices b V (U c) p).Nonempty ∧
      rankOne ψ ∉ choices b V (U c) p ∧ p/4 < sInf (jointCosts b V (U c) ψ p) by
    refine ⟨fun hi => (h 1 zero_lt_one le_rfl).2.1 ?_,hzero,h⟩
    rw [hi 1 ⟨zero_le_one,le_rfl⟩]
    exact hzero
  intro p hp hp'
  have hl : p/4 < sInf (jointCosts b V (U c) ψ p) := by
    have hh : 1/4 < sInf (jointCosts b V (U c) ψ p)/p := by
      linarith only [(abs_lt.mp (hratio p hp hp')).1]
    linarith only [(lt_div_iff₀ hp).mp hh]
  obtain ⟨_,σ,hs,_⟩ := (hc p hp.le hp').1
  refine ⟨⟨_,σ,hs,rfl⟩,?_,hl⟩
  rintro ⟨ρ,hr,heq⟩
  have hm : (0:ℝ) ∈ jointCosts b V (U c) ψ p := ⟨ρ,hr,by rw [heq,pure_eq hn]⟩
  exact (not_lt_of_ge (csInf_le ⟨0,joint_lower_zero b V (U c) ψ p hn hv hu hp.le hp'⟩ hm))
    (lt_trans (by positivity) hl)

#print axioms joint_lower_zero
#print axioms joint_free
#print axioms pure_choice
#print axioms loss_fock
end Detector.Marginal
