import ProgramCoherenceStates

/-! Nonuniqueness of the joint optimizer at strictly positive cost.
A scalar off branch shares exactly one of the displayed phases of the
on branch. The coherence has opposite signs in the two realizations. -/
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

open Detector.Resonant
variable [CompleteSpace H]

theorem signed_pair (e : HilbertBasis ι ℂ H)
    (hv : ∀ x, V x = z • x) (he : U a = z • a) (hf : U b = w • b)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hψ : ‖ψ‖ = 1)
    (hp : 0 < p) (hq : p < 1) :
    ∃ σ τ, ProgramState e V U p σ ∧ ProgramState e V U p τ ∧ σ ≠ τ ∧
      LeftBlock σ = LeftBlock τ ∧ RightBlock σ = RightBlock τ ∧
      dataMargin σ = mix p (rankOne ψ) (mixture a b) ∧
      dataMargin τ = mix p (rankOne ψ) (mixture a b) := by
  let r := Real.sqrt (1-p)
  let s := Real.sqrt (p/2)
  have hr : r^2 = 1-p := Real.sq_sqrt (by linarith)
  have hs : s^2 = p/2 := Real.sq_sqrt (by positivity)
  have hr' : (-r)^2 = 1-p := by rw [neg_sq,hr]
  obtain ⟨hσ,hm⟩ := coupled_program e hv he hf ha hb hψ hr hs
  obtain ⟨hτ,hn⟩ := coupled_program e hv he hf ha hb hψ hr' hs
  refine ⟨_,_,hσ,hτ,?_,by rw [coupled_left,coupled_left,neg_sq],
    by rw [coupled_right,coupled_right],hm,hn⟩
  intro h
  have heq := congrArg (fun T : Joint H →L[ℂ] Joint H => T (pair ψ 0) true) h
  dsimp only at heq
  rw [coupled_cross hψ,coupled_cross hψ] at heq
  have ha' : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
  have hh := Complex.ofReal_injective ((smul_left_injective ℂ ha') heq)
  have hpos : 0 < r*s :=
    mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by positivity))
  linarith

def TwoOptima (e : HilbertBasis ι ℂ H) (V U : H ≃ₗᵢ[ℂ] H) (ψ : H) (p d : ℝ) : Prop :=
  IsLeast (jointCosts e V U ψ p) d ∧
    ∃ σ τ, ProgramState e V U p σ ∧ ProgramState e V U p τ ∧ σ ≠ τ ∧
      LeftBlock σ = LeftBlock τ ∧ RightBlock σ = RightBlock τ ∧
      singularNorm (rankOne ψ - dataMargin σ)/2 = d ∧
      singularNorm (rankOne ψ - dataMargin τ)/2 = d

theorem balanced_nonunique (e : HilbertBasis ι ℂ H)
    (hv : ∀ x, V x = z • x) (he : U a = z • a) (hf : U b = w • b)
    (hne : z ≠ w) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ho : ⟪a,b⟫ = 0)
    (hp : 0 < p) (hq : p < 1) : TwoOptima e V U (plus a b) p (p/2) := by
  have hψ := (orthonormal_pair ha hb ho).1
  have hv' : ∃ ρ, BranchState V ρ :=
    ⟨_,normal_pure hψ,fun x => by rw [hv,hv,map_smul]⟩
  have hu : ∃ τ, BranchState U τ :=
    ⟨_,normal_trial ha hb,mixture_fixed he hf⟩
  have least := joint_minimum e hψ hv' hu hp.le hq.le
  have hj : jointCosts e V U (plus a b) p = attainable (plus a b) U p :=
    joint_costs_eq e hv hu hp.le hq.le _
  have hi : sInf (jointCosts e V U (plus a b) p) = p/2 := by
    rw [hj]
    exact balanced hp.le hq.le ha hb ho he hf hne
  rw [hi] at least
  obtain ⟨σ,τ,hσ,hτ,hne',hl,hr,hm,hn⟩ :=
    signed_pair e hv he hf ha hb hψ hp hq
  have ht := trial_bound hp.le hq.le ha hb ho hψ
  rw [scaled_plus,sub_self,norm_zero] at ht
  have hc : singularNorm (rankOne (plus a b) - dataMargin σ)/2 = p/2 := by
    refine le_antisymm ?_ (least.2 ⟨σ,hσ,rfl⟩)
    rw [hm]
    linarith
  exact ⟨least,σ,τ,hσ,hτ,hne',hl,hr,hc,by rw [hn,← hm]; exact hc⟩

#print axioms signed_pair
#print axioms balanced_nonunique
end Detector.Marginal
