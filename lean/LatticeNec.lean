import LatticeNecOrbit
import LatGraphSpectrum

/-! Necessity of the energy lattice for an exact scalar return, including
spectral points that are not eigenvalues. -/
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Spectral
open Detector.Generator
set_option maxHeartbeats 1200000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : H → H → Prop} {G : ℝ → H ≃ₗᵢ[ℂ] H}

theorem wave_arg {z : ℂ} (hz : ‖z‖ = 1) : wave 1 (-z.arg) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  simpa only [wave,hz,Complex.ofReal_one,one_mul,Complex.ofReal_neg,neg_neg] using h

theorem scalar_return_iff (W : H ≃ₗᵢ[ℂ] H) :
    (∃ z : ℂ, ∀ x, W x = z • x) ↔ (∃ θ : ℝ, ∀ x, W x = wave 1 θ • x) := by
  refine ⟨?_,fun ⟨θ,h⟩ => ⟨_,h⟩⟩
  rintro ⟨z,hz⟩
  by_cases hx : ∃ x : H, x ≠ 0
  · obtain ⟨x,hx⟩ := hx
    have hn : ‖z‖ = 1 := by
      apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hx)
      rw [one_mul,← norm_smul,← hz,W.norm_map]
    exact ⟨-z.arg,fun v => by rw [wave_arg hn,hz]⟩
  · push_neg at hx
    exact ⟨0,fun v => by rw [hx v,map_zero,smul_zero]⟩

variable [CompleteSpace H]

theorem grid_of_return (hG : Autonomous K G) {T : ℝ} (hT : 0<T) (θ : ℝ)
    (he : ∀ x, G T x = wave 1 θ • x) : spec K ⊆ grid T θ := by
  have hk := Detector.General.Affine.selfadjoint hG
  have hu (y : H) (hy : K 0 y) : y = 0 := by
    have h := (hG.generator _ _).mp hy
    simp only [map_zero] at h
    exact (smul_eq_zero.mp (h.unique (hasDerivAt_const (0:ℝ) (0:H)))).resolve_left
      (neg_ne_zero.mpr Complex.I_ne_zero)
  intro z hz
  have hr := spec_real hk hu hz
  rw [hr] at hz ⊢
  exact (wave_iff hT θ z.re).mp
    (wave_of_approx hG hT θ z.re he ((approx_iff hk hu _).mp hz))

theorem grid_of_scalar (hG : Autonomous K G) {T : ℝ} (hT : 0 < T)
    (he : ∃ z : ℂ, ∀ x, G T x = z • x) : ∃ θ, spec K ⊆ grid T θ := by
  obtain ⟨θ,hθ⟩ := (scalar_return_iff (G T)).mp he
  exact ⟨θ,grid_of_return hG hT θ hθ⟩

#print axioms wave_arg
#print axioms scalar_return_iff
#print axioms grid_of_return
#print axioms grid_of_scalar
end Detector.Spectral
