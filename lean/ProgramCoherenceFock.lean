import ProgramCoherenceBalanced
import FockLoss

/-! The degenerate case of identical scalar branches, specialized to the
uncoupled Fock model. The two program states have the same pure data
marginal, even though their coherences have opposite signs. -/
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

theorem duplicate_mixture (ψ : H) : mixture ψ ψ = rankOne ψ := by
  apply ContinuousLinearMap.ext
  intro x
  rw [mixture_apply,projection_apply]
  change ((1/2:ℝ):ℂ) • (⟪ψ,x⟫ • ψ + ⟪ψ,x⟫ • ψ) = ⟪ψ,x⟫ • ψ
  push_cast
  module

theorem free_nonunique [CompleteSpace H] (e : HilbertBasis ι ℂ H) (hψ : ‖ψ‖ = 1)
    (hv : ∀ x, V x = z • x) (hp : 0 < p) (hq : p < 1) :
    TwoOptima e V V ψ p 0 ∧
    ∃ σ τ, ProgramState e V V p σ ∧ ProgramState e V V p τ ∧ σ ≠ τ ∧
      LeftBlock σ = LeftBlock τ ∧ RightBlock σ = RightBlock τ ∧
      dataMargin σ = rankOne ψ ∧ dataMargin τ = rankOne ψ := by
  obtain ⟨σ,τ,hσ,hτ,hne,hl,hr,hm,hn⟩ :=
    signed_pair e hv (hv ψ) (hv ψ) hψ hψ hψ hp hq
  have h : mix p (rankOne ψ) (mixture ψ ψ) = rankOne ψ := by
    rw [duplicate_mixture,mix,← add_smul,← Complex.ofReal_add,sub_add_cancel,
      Complex.ofReal_one,one_smul]
  rw [h] at hm hn
  have hz : singularNorm (rankOne ψ - rankOne ψ) / 2 = 0 := by
    rw [singular_distance hψ (normal_pure hψ),
      mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact le_antisymm (distance_le (fun v _ => by rw [pure_test,sub_self,abs_zero]))
      ((abs_nonneg _).trans (test_le _ _ 0 (by simp)))
  exact ⟨⟨joint_free e hψ hv hp.le hq.le,σ,τ,hσ,hτ,hne,hl,hr,
      by rw [hm,hz],by rw [hn,hz]⟩,
    σ,τ,hσ,hτ,hne,hl,hr,hm,hn⟩

open Detector.Boson Detector.Boson.Graph Detector.Boson.Smear

theorem fock_zero_nonunique {T a : ℝ} (f : Smear a) (hT : 0 < T) (q : ℕ)
    {κ : Type*} (e : HilbertBasis κ ℂ (Joint F)) (hp : 0 < p) (hq : p < 1) :
    let d := f.modes hT referenceAxis_unit
    let ψ := (d.field.probe 0 q).e
    let V := group d q hT 0 T
    TwoOptima e V V ψ p 0 ∧
    ∃ σ τ, ProgramState e V V p σ ∧ ProgramState e V V p τ ∧ σ ≠ τ ∧
      LeftBlock σ = LeftBlock τ ∧ RightBlock σ = RightBlock τ ∧
      dataMargin σ = rankOne ψ ∧ dataMargin τ = rankOne ψ := by
  intro d ψ V
  have hn : ‖ψ‖ = 1 := (d.field.probe 0 q).en
  have hv (x : Joint F) : V x = (-1:ℂ)^q • x :=
    (free_group d q hT T x).trans (freeJoint_closes hT q x)
  exact free_nonunique e hn hv hp hq

#print axioms duplicate_mixture
#print axioms free_nonunique
#print axioms fock_zero_nonunique
end Detector.Marginal
