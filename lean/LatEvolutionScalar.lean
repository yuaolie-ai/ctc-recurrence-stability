import LatticeNecBase
import LatResolvent

/-! Difference quotients of the scalar time phase, regularized by one
resolvent factor. The estimate is uniform in the unbounded real energy. -/
open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Spectral
open Detector.Generator Detector.Stone

def waveError (E t h : ℝ) (r : ℂ) : ℂ :=
  (h:ℂ)⁻¹ * ((wave (t+h) E - wave t E) * r) - wave t E * (r-1)

theorem wave_error_limit (E t : ℝ) (r : ℂ) (he : (1+Complex.I*(E:ℂ))*r = 1) :
    Tendsto (fun h : ℝ => waveError E t h r) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
  have hh := ((wave_deriv E t).tendsto_slope_zero.mul_const r).sub
    (tendsto_const_nhds (x := wave t E * (r-1)))
  have hz : wave t E * (-(E:ℂ) * Complex.I) * r - wave t E * (r-1) = 0 := by
    linear_combination -(wave t E) * he
  rw [hz] at hh
  exact hh.congr fun h => by
    dsimp only [waveError]
    rw [Complex.real_smul,Complex.ofReal_inv,mul_assoc]

theorem wave_error_bound (E t h : ℝ) (r : ℂ) (he : (1+Complex.I*(E:ℂ))*r = 1) :
    ‖waveError E t h r‖ ≤ 2 * (‖r‖+1) := by
  have hd := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := |E|) (fun u _ => (wave_deriv E u).hasDerivWithinAt)
    (fun u _ => by simp only [norm_mul,wave_unit,norm_neg,Complex.norm_I,
      Complex.norm_real,Real.norm_eq_abs,one_mul,mul_one,le_refl])
    (Set.mem_univ t) (Set.mem_univ (t+h))
  rw [add_sub_cancel_left,Real.norm_eq_abs] at hd
  have hi : Complex.I * (E:ℂ) * r = 1-r := by linear_combination he
  have hr : |E| * ‖r‖ ≤ ‖r‖+1 := by
    have ht := norm_sub_le (1:ℂ) r
    rw [← hi,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
      Real.norm_eq_abs,norm_one,add_comm] at ht
    exact ht
  unfold waveError
  apply (norm_sub_le _ _).trans
  rw [two_mul]
  apply add_le_add
  · rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,norm_mul]
    by_cases hh : h = 0
    · rw [hh,abs_zero,inv_zero,zero_mul]
      positivity
    have hp := abs_pos.mpr hh
    rw [← div_eq_inv_mul,div_le_iff₀ hp]
    apply (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hr hp.le
  · rw [norm_mul,wave_unit,one_mul]
    simpa only [norm_one] using norm_sub_le r (1:ℂ)

#print axioms wave_error_limit
#print axioms wave_error_bound
end Detector.Spectral
