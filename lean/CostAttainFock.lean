import CostAttain
import RelativeCostFock

/-! Exact threshold for the resonant Fock-space preparation problem. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
namespace Detector.Marginal
open Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ψ : H} {ρ τ : H →L[ℂ] H} {p d : ℝ} {V U : H ≃ₗᵢ[ℂ] H}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Detector.Boson Detector.Boson.Graph Detector.Boson.Smear

theorem fock_minimum {T a : ℝ} {q : ℕ} (f : Smear a)
    (hT : 0 < T) (hq : 0 < q) (ha : 0 < a) (haq : a < T/(4*q))
    {κ : Type*} (b : HilbertBasis κ ℂ (Joint F)) :
    let d := f.modes hT referenceAxis_unit
    let ψ := (d.field.probe 0 q).e
    let V := group d q hT 0 T
    let U := fun c => group d q hT c T
    ∀ᶠ c in 𝓝[≠] (0:ℝ), ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      IsLeast (jointCosts b V (U c) ψ p) (sInf (jointCosts b V (U c) ψ p)) ∧
      ∀ ε : ℝ, (∃ σ, ProgramState b V (U c) p σ ∧
        singularNorm (rankOne ψ - dataMargin σ)/2 ≤ ε) ↔
        sInf (jointCosts b V (U c) ψ p) ≤ ε := by
  intro d ψ V U
  have hn : ‖ψ‖ = 1 := (d.field.probe 0 q).en
  have hv (x : Joint F) : V x = (-1:ℂ)^q • x :=
    (free_group d q hT T x).trans (freeJoint_closes hT q x)
  have hv' : ∃ ρ, BranchState V ρ :=
    ⟨_,normal_pure hn,fun x => by rw [hv,hv,map_smul]⟩
  obtain ⟨_,_,h⟩ := fock_cost f hT hq ha haq
  filter_upwards [h] with c hc
  intro p hp hq'
  obtain ⟨_,_,τ,_,ht,he,_⟩ := (hc p hp hq').1
  have hu : ∃ τ, BranchState (U c) τ := ⟨τ,ht,he⟩
  have hm := joint_minimum b hn hv' hu hp hq'
  refine ⟨hm,fun ε => ⟨?_,?_⟩⟩
  · rintro ⟨σ,hσ,hε⟩
    exact (hm.2 (show singularNorm (rankOne ψ - dataMargin σ)/2 ∈
      jointCosts b V (U c) ψ p from ⟨σ,hσ,rfl⟩)).trans hε
  · intro hε
    obtain ⟨σ,hσ,heq⟩ := hm.1
    exact ⟨σ,hσ,heq.ge.trans hε⟩

#print axioms fock_minimum
end Detector.Marginal
