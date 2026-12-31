import EnergyModel
import StoneExistence

/-! The lattice criterion for an arbitrary self-adjoint Hamiltonian.
No spectral family, diagonalizing basis, or bounded generator is supplied.
The endpoint here is the evolution itself, with identity identification. -/

open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open Detector.Generator Detector.Stone
variable {K : H → H → Prop} {G : ℝ → H ≃ₗᵢ[ℂ] H}

theorem return_of_grid (hG : Autonomous K G) {T : ℝ} (hT : 0 < T) (θ : ℝ)
    (hg : spec K ⊆ grid T θ) (x : H) : G T x = wave 1 θ • x := by
  obtain ⟨hk,hu⟩ := generator_data hG
  obtain ⟨P⟩ := reg_exists hk hu
  obtain ⟨M,hr,h⟩ := energy_model hk hu P
  let e := fun z : spectrum ℂ P.R => energy z.val
  have hm : Measurable e := energy_measurable.comp measurable_subtype_coe
  have hw := dynamics_rep hG P hr (wave_rep M hm)
    (fun v => (h v).mono fun _ a => a.2) T
  have eq : (G T : H →L[ℂ] H) = wave 1 θ • (1 : H →L[ℂ] H) := by
    apply hw.ae_eq ((Rep.one M).scale (wave 1 θ))
    intro v
    filter_upwards [h v] with z hz
    exact ((wave_iff hT θ (e z)).mpr (hg hz.1)).trans (mul_one _).symm
  exact DFunLike.congr_fun eq x

/-- Fixed phase, with the sign convention of the manuscript. -/
theorem return_iff_grid (hG : Autonomous K G) {T : ℝ} (hT : 0 < T) (θ : ℝ) :
    (∀ x, G T x = wave 1 θ • x) ↔ spec K ⊆ grid T θ :=
  ⟨grid_of_return hG hT θ,return_of_grid hG hT θ⟩

theorem scalar_iff_grid (hG : Autonomous K G) {T : ℝ} (hT : 0 < T) :
    (∃ z : ℂ, ∀ x, G T x = z • x) ↔ ∃ θ, spec K ⊆ grid T θ := by
  rw [scalar_return_iff]
  exact exists_congr (return_iff_grid hG hT)

/-- A graph-only formulation with the physical group constructed by Stone. -/
theorem stone_lattice (hk : AdjGraph K) (hu : ∀ y, K 0 y → y = 0) :
    ∃! G, Autonomous K G ∧ ∀ T : ℝ, 0 < T → ∀ θ : ℝ,
      (∀ x, G T x = Complex.exp (-((θ:ℂ)) * Complex.I) • x) ↔
        spec K ⊆ {z | ∃ n : ℤ, z = (((θ + 2 * Real.pi * n) / T : ℝ) : ℂ)} := by
  obtain ⟨G,hG,huniq⟩ := stone hk hu
  refine ⟨G,⟨hG,fun T hT θ => ?_⟩,fun V hv => huniq V hv.1⟩
  simpa only [wave,one_mul,grid] using return_iff_grid hG hT θ

#print axioms return_of_grid
#print axioms return_iff_grid
#print axioms scalar_iff_grid
#print axioms stone_lattice
end Detector.Spectral
