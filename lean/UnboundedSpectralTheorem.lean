import SpectralExistence
import SpectralUniqueness
import LatticeTheorem
import ScalarCriterion

/-! A graph formulation and an operator-on-a-submodule formulation.
Both construct the evolution and PVM and prove the full lattice criterion. -/

open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open Detector.Generator Detector.Stone
variable {K : H → H → Prop} {G : ℝ → H ≃ₗᵢ[ℂ] H}

theorem ray_iff_grid (hG : Autonomous K G) {T : ℝ} (ht : 0 < T) :
    (∀ x : H, ‖x‖ = 1 → ∃ z : ℂ, G T x = z • x) ↔
      ∃ θ, spec K ⊆ grid T θ := by
  rw [← scalar_iff_grid hG ht]
  refine ⟨?_,fun ⟨z,hz⟩ x _ => ⟨z,hz x⟩⟩
  intro h
  by_contra hnot
  obtain ⟨a,b,ha,_,ho,hn⟩ :=
    (Detector.General.nonscalar_iff (G T : H →L[ℂ] H)).mp hnot
  obtain ⟨z,hz⟩ := h a ha
  apply hn
  change ⟪b,G T a⟫ = 0
  rw [hz,inner_smul_right,ho,mul_zero]

theorem spectral_theorem (hk : AdjGraph K) (hu : ∀ y, K 0 y → y = 0) :
    ∃ G P μ L, Autonomous K G ∧ Resolves K G P μ L ∧
      (∀ V Q ν N, Autonomous K V → Resolves K V Q ν N →
        G = V ∧ μ = ν ∧ (∀ s, MeasurableSet s → P.proj s = Q.proj s) ∧ L = N) ∧
      (∀ T : ℝ, 0 < T → ∀ θ : ℝ,
        (∀ x, G T x = wave 1 θ • x) ↔ spec K ⊆ grid T θ) := by
  obtain ⟨G,hG,_⟩ := stone hk hu
  obtain ⟨P,μ,L,h⟩ := spectral_existence hG
  exact ⟨G,P,μ,L,hG,h,fun _ _ _ _ hv b => spectral_unique hG h hv b,
    fun _ hT => return_iff_grid hG hT⟩

theorem spectral_operator (D : Submodule ℂ H) (A : D →ₗ[ℂ] H)
    (h : ∀ x y : H, (∃ v : D, ↑v = x ∧ A v = y) ↔
      ∀ v : D, ⟪x,A v⟫ = ⟪y,(v:H)⟫) :
    let k := fun x y : H => ∃ v : D, ↑v = x ∧ A v = y
    ∃ G P μ L, Autonomous k G ∧ Resolves k G P μ L ∧
      (∀ V Q ν N, Autonomous k V → Resolves k V Q ν N →
        G = V ∧ μ = ν ∧ (∀ s, MeasurableSet s → P.proj s = Q.proj s) ∧ L = N) ∧
      (∀ T : ℝ, 0 < T → ∀ θ : ℝ,
        (∀ x, G T x = wave 1 θ • x) ↔ spec k ⊆ grid T θ) := by
  obtain ⟨G,hG,_⟩ := stone_operator D A h
  obtain ⟨hk,hu⟩ := generator_data hG
  exact spectral_theorem hk hu

#print axioms ray_iff_grid
#print axioms spectral_theorem
#print axioms spectral_operator
end Detector.Spectral
