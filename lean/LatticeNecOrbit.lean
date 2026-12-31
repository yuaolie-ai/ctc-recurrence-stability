import LatticeNecBase
import AffineEvolutionDomain

/-! A graph residual bounds the orbit error for all real times.
No operator-norm differentiability of the unitary group is assumed. -/
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Spectral
open Detector.Generator
set_option maxHeartbeats 1200000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : H → H → Prop} {G : ℝ → H ≃ₗᵢ[ℂ] H}

theorem wave_cancel (t E : ℝ) : wave t (-E) * wave t E = 1 := by
  simp [wave,← Complex.exp_add]

theorem shifted_deriv (hG : Autonomous K G) {x y : H}
    (h : K x y) (E t : ℝ) :
    HasDerivAt (fun r => wave r (-E) • G r x)
      (wave t (-E) • (-Complex.I • G t (y-(E:ℂ) • x))) t := by
  have hd := (wave_deriv (-E) t).smul (hG.domain h t).2
  convert hd using 1
  rw [map_sub,map_smul,Complex.ofReal_neg,neg_neg]
  module

theorem orbit_error (hG : Autonomous K G) {x y : H}
    (h : K x y) (t E : ℝ) :
    ‖G t x - wave t E • x‖ ≤ |t| * ‖y-(E:ℂ) • x‖ := by
  have he := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := ‖y-(E:ℂ) • x‖)
    (fun r _ => (shifted_deriv hG h E r).hasDerivWithinAt)
    (fun r _ => by simp only [norm_smul,wave_unit,norm_neg,Complex.norm_I,
      LinearIsometryEquiv.norm_map,one_mul,le_refl])
    (Set.mem_univ (0:ℝ)) (Set.mem_univ t)
  have hz : wave 0 (-E) = 1 := by simp [wave]
  simp only [hz,one_smul,hG.zero,sub_zero,Real.norm_eq_abs] at he
  rw [← one_mul ‖G t x - wave t E • x‖,← wave_unit t (-E),← norm_smul,
    smul_sub,smul_smul,wave_cancel,one_smul,mul_comm]
  exact he

theorem wave_of_approx (hG : Autonomous K G) {T : ℝ} (hT : 0 < T) (θ E : ℝ)
    (he : ∀ x, G T x = wave 1 θ • x)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ x y, K x y ∧ ‖x‖ = 1 ∧ ‖y-(E:ℂ) • x‖ < ε) :
    wave T E = wave 1 θ := by
  by_contra hn
  have hn' := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hn))
  obtain ⟨x,y,h,hx,hy⟩ := ha _ (div_pos hn' hT)
  have hh := orbit_error hG h T E
  rw [he,← sub_smul,norm_smul,hx,mul_one,abs_of_pos hT,mul_comm] at hh
  exact (not_lt.mpr hh) ((lt_div_iff₀ hT).mp hy)

#print axioms wave_cancel
#print axioms shifted_deriv
#print axioms orbit_error
#print axioms wave_of_approx
end Detector.Spectral
