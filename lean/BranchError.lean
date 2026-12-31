import TwoLimits

/-! The remainder after the linear energy shift, in a two-sided
neighbourhood of zero coupling. -/
open Filter Topology Asymptotics
namespace Detector.Branch

theorem energy_error {E : ℝ → ℝ} {s : ℝ} (ha : AnalyticAt ℝ E 0)
    (h0 : E 0 = 0) (hd : HasDerivAt E s 0) :
    (fun c => E c - s*c) =O[𝓝 (0:ℝ)] (fun c => c^2) := by
  obtain ⟨p,hp⟩ := ha
  have h1 : p.coeff 1 = s := hp.hasDerivAt.unique hd
  have hlin (c : ℝ) : p.partialSum 2 c = s*c := by
    rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_one,
      hp.coeff_zero, h0, zero_add, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      h1, pow_one, smul_eq_mul, mul_comm]
  apply IsBigO.of_norm_right
  simpa only [zero_add, hlin, norm_pow] using hp.isBigO_sub_partialSum_pow 2

#print axioms energy_error
end Detector.Branch
