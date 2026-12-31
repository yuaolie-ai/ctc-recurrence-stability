import PauliExample

/-! A shared first variation, but quadratic loss of exact recurrence. -/
open scoped ComplexInnerProductSpace
open Filter Topology Detector.Generator Detector.Clifford Detector.Tolerance Detector.Return
noncomputable section
namespace Detector.Pauli
set_option maxHeartbeats 1200000

theorem same_first (T : ℝ) :
    HasDerivAt (fun u : ℝ => (Real.pi/T) • mixOp ZI XX 1 u) ((Real.pi/T) • XX) 0 ∧
    HasDerivAt (fun u : ℝ => (Real.pi/T) • mixOp ZI XX (Real.cos u) (Real.sin u))
      ((Real.pi/T) • XX) 0 := by
  have hd (f g : ℝ → ℝ) (hf : HasDerivAt f 0 0) (hg : HasDerivAt g 1 0) :
      HasDerivAt (fun u : ℝ => (Real.pi/T) • mixOp ZI XX (f u) (g u)) ((Real.pi/T) • XX) 0 := by
    have hz : (0:ℝ) • ZI = 0 := by ext v; simp
    simpa only [mixOp,Complex.coe_smul,hz,one_smul,zero_add] using
      (((hf.smul_const ZI).add (hg.smul_const XX)).const_smul (Real.pi/T))
  exact ⟨hd (fun _ => 1) (fun u => u) (hasDerivAt_const _ _) (hasDerivAt_id' _),
    hd Real.cos Real.sin (by simpa using Real.hasDerivAt_cos 0) (by simpa using Real.hasDerivAt_sin 0)⟩

theorem quadratic_limit :
    Tendsto (fun u : ℝ => |Real.sin (Real.pi*Real.sqrt (1+u^2))| / u^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (Real.pi/2)) := by
  have h : HasDerivAt (fun t : ℝ => Real.sin (Real.pi * Real.sqrt (1+t))) (-(Real.pi/2)) 0 := by
    have h₀ := ((hasDerivAt_id' (0:ℝ)).const_add 1).sqrt (by norm_num)
    convert (h₀.const_mul Real.pi).sin using 1
    simp
    ring
  have hsq : Tendsto (fun u : ℝ => u^2) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using ((show Tendsto (fun u : ℝ => u) (𝓝[≠] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).pow 2)
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact pow_ne_zero 2 (show u ≠ 0 from hu)
  have ht := (h.tendsto_slope_zero.comp hsq).norm
  simpa [Function.comp_def,Real.norm_eq_abs,abs_mul,abs_of_pos Real.pi_pos,
    abs_inv,abs_pow,abs_div,div_eq_mul_inv,mul_comm] using ht

#print axioms same_first
#print axioms quadratic_limit
end Detector.Pauli
