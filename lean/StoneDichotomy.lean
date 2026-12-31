import StoneExistence

/-! The structural instability theorem with no input time evolution. -/

open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 170000
namespace Detector.Stone
open Detector.Generator
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : H → H → Prop}

open Detector.General.Affine Detector.General.AnalyticEndpoint
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem stone_family (hk : AdjGraph K) (hu : ∀ y, K 0 y → y = 0)
    (J : P →L[ℝ] (H →L[ℂ] H)) (hs : ∀ p x y, ⟪x,J p y⟫ = ⟪J p x,y⟫)
    (S : H ≃ₗᵢ[ℂ] H) (T : ℝ) :
    ∃! G : P → ℝ → H ≃ₗᵢ[ℂ] H,
    (∀ p, Autonomous (fun x y => K x (y - J p x)) (G p)) ∧
    let E := endpoint G S T
    (∀ p, AdjGraph (fun x y => K x (y - J p x))) ∧
    (∀ p q, ‖(E q : H →L[ℂ] H) - (E p : H →L[ℂ] H)‖ ≤ |T| * ‖J q - J p‖) ∧
    (∀ p v : P, ∃ F : ℂ → H →L[ℂ] H, AnalyticOnNhd ℂ F Set.univ ∧
      ∀ (s : ℝ) (x : H), E (p+s • v) x = E p (F s x)) ∧
    ((∀ p, AllReturns E p) ∨
      (IsClosed {p | AllReturns E p} ∧ interior {p | AllReturns E p} = ∅ ∧
       ∃ a : H, ‖a‖ = 1 ∧ IsOpen {p | ¬RayReturns E a p} ∧ Dense {p | ¬RayReturns E a p})) := by
  obtain ⟨U,hU,_⟩ := stone hk hu
  exact ⟨_,⟨generates hU J hs,bounded_family hU J hs S T⟩,
    fun G hG => unique_dynamics hU J hs G hG.1⟩

#print axioms stone_family
end Detector.Stone
