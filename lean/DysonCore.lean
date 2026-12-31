import AllTimeDyson

/-! Initial strong derivative on the union of the particle sectors.
The k ≥ 2 remainder has a uniform quadratic estimate for |t| ≤ 1. -/
open Filter Topology Asymptotics
noncomputable section
namespace Detector.ParticleData

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H]
  [CompleteSpace H] {B : ℝ} (D : ParticleData H B)
  {W : ℝ → H ≃ₗᵢ[ℂ] H} {m : ℕ} {x : H}

theorem dyson_core_tail (hW : ∀ t, D.IsEvolution t (W t)) (hx : D.P m x = x)
    {t : ℝ} (ht : |t| ≤ 1) :
    ‖W t x - (x + D.coeff 0 1 x t)‖ ≤
      ((∑' k, majorant B m (k+2)) * ‖x‖) * t^2 := by
  have hs := (hasSum_nat_add_iff' 2).mpr ((hW t).forward hx)
  rw [Finset.sum_range_succ,Finset.range_one,Finset.sum_singleton,
    show D.coeff 0 0 x t = x from rfl] at hs
  have hm := ((summable_nat_add_iff 2).mpr (majorant_summable B m D.nonneg)).hasSum
  apply hs.norm_le_of_bounded ((hm.mul_right ‖x‖).mul_right (t^2))
  intro k
  apply (D.coeff_bound hx 0 (k+2) t).trans
  rw [sub_zero,majorant_scale,mul_right_comm]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_of_le_one (abs_nonneg _) ht (Nat.le_add_left 2 k)).trans_eq (sq_abs t))
    (mul_nonneg (majorant_nonneg D.nonneg _ _) (norm_nonneg _))

theorem dyson_first_deriv (hx : D.P m x = x) :
    HasDerivAt (D.coeff 0 1 x) (D.G 0 x) 0 := by
  have he : D.coeff 0 1 x = dysonCoeff (D.C (m+1)) 0 1 x := by
    funext t
    exact (D.stable hx _ _ _ t le_rfl).symm
  have hg : D.C (m+1) 0 x = D.G 0 x := by
    rw [D.compress,D.proj_mono (Nat.le_succ m) hx,D.raise m 0 x hx]
  rw [he,← hg]
  exact dysonCoeff_deriv (D.continuous (m+1)) 0 0 x 0

theorem dyson_core_deriv (hW : ∀ t, D.IsEvolution t (W t)) (hx : D.P m x = x) :
    HasDerivAt (fun t => W t x) (D.G 0 x) 0 := by
  let r := fun t => W t x - (x + D.coeff 0 1 x t)
  have hr : r =O[𝓝 (0:ℝ)] (fun t => t^2) := by
    apply IsBigO.of_bound ((∑' k, majorant B m (k+2)) * ‖x‖)
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) zero_lt_one] with t ht
    have ht' : |t| < 1 := by simpa [Metric.mem_ball,Real.dist_eq] using ht
    rw [Real.norm_of_nonneg (sq_nonneg t)]
    exact D.dyson_core_tail hW hx ht'.le
  have h₀ : r 0 = 0 := by
    simpa only [r,ne_eq,zero_pow (by decide : 2 ≠ 0),mul_zero,norm_le_zero_iff]
      using D.dyson_core_tail hW hx (t := 0) (by simp)
  have hd : HasDerivAt r 0 0 := by
    rw [hasDerivAt_iff_isLittleO]
    simpa only [h₀,sub_zero,smul_zero,pow_one] using
      hr.trans_isLittleO (isLittleO_pow_pow (by decide : 1 < 2))
  have h := hd.add ((D.dyson_first_deriv hx).const_add x)
  simpa only [r,sub_add_cancel,zero_add] using h

#print axioms dyson_core_tail
#print axioms dyson_first_deriv
#print axioms dyson_core_deriv
end Detector.ParticleData
