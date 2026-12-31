import PauliFlow

/-! The input is fixed along the linear two-qubit path. Its residual
has a uniform quartic remainder, including the unperturbed point. -/
open Filter Topology Asymptotics
open Detector.Clifford Detector.Tolerance Detector.Return
noncomputable section
namespace Detector.Pauli
set_option maxHeartbeats 1400000

theorem sine_linear_error {t : ℝ} (ht : 0 ≤ t) : |Real.sin t - t| ≤ t^2 := by
  have hc (s : ℝ) (hs : s ∈ Set.Icc 0 t) : ‖Real.cos s - 1‖ ≤ t := by
    have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.cos) (f' := fun r => -Real.sin r) (C := 1)
      (fun r _ => (Real.hasDerivAt_cos r).hasDerivWithinAt)
      (fun r _ => by rw [norm_neg,Real.norm_eq_abs]; exact Real.abs_sin_le_one r)
      (Set.mem_univ (0:ℝ)) (Set.mem_univ s)
    rw [Real.cos_zero,sub_zero,one_mul,Real.norm_of_nonneg hs.1] at h
    exact h.trans hs.2
  have h := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => Real.sin s - s) (f' := fun s => Real.cos s - 1) (C := t)
    (fun s _ => ((Real.hasDerivAt_sin s).sub (hasDerivAt_id' s)).hasDerivWithinAt)
    hc (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
  simpa only [Real.sin_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg ht,pow_two] using h

theorem residual_quartic (u : ℝ) :
    |(|Real.sin (Real.pi*Real.sqrt (1+u^2))|) - Real.pi*u^2/2| ≤
      (Real.pi/8 + Real.pi^2/4)*u^4 := by
  let r := Real.sqrt (1+u^2)
  let t := Real.pi*(r-1)
  have hr : 1 ≤ r := by
    have h : r^2 = 1+u^2 := Real.sq_sqrt (by positivity)
    have h' : 0 ≤ r := Real.sqrt_nonneg _
    nlinarith [sq_nonneg u]
  have ht : 0 ≤ t := mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hr)
  obtain ⟨h₁,h₂⟩ := quartic u
  have ht' : t ≤ Real.pi*u^2/2 := by unfold t r; linarith only [h₁]
  have hu : |t-Real.pi*u^2/2| ≤ Real.pi*u^4/8 := by
    rw [abs_of_nonpos (sub_nonpos.mpr ht')]
    unfold t r
    linarith only [h₂]
  have hs : |Real.sin (Real.pi*r)| = |Real.sin t| := by
    unfold t
    rw [mul_sub,mul_one,Real.sin_sub_pi,abs_neg]
  rw [hs]
  have hl : |(|Real.sin t|) - t| ≤ t^2 := by
    simpa only [abs_of_nonneg ht] using (abs_abs_sub_abs_le (Real.sin t) t).trans
      (sine_linear_error ht)
  have hsq := pow_le_pow_left₀ ht ht' 2
  exact (abs_sub_le _ t _).trans ((add_le_add (hl.trans hsq) hu).trans_eq (by ring))

theorem fixed_residual_bound {T : ℝ} (ht : 0 < T) (u : ℝ) :
    |residual (flow T 1 u T) (rankOne input) - Real.pi*u^2/2| ≤
      (Real.pi/8 + Real.pi^2/4)*u^4 := by
  have h := (balanced_input (flow_graph T 1 u) ht (fun _ => rfl) (by positivity)).1
  rw [h,one_pow]
  exact residual_quartic u

theorem fixed_residual_expansion {T : ℝ} (ht : 0 < T) :
    (fun u => residual (flow T 1 u T) (rankOne input) - Real.pi*u^2/2)
      =O[𝓝 (0:ℝ)] (fun u => u^4) := by
  apply IsBigO.of_bound (Real.pi/8 + Real.pi^2/4)
  filter_upwards with u
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity : 0 ≤ u^4)]
  exact fixed_residual_bound ht u

#print axioms sine_linear_error
#print axioms residual_quartic
#print axioms fixed_residual_bound
#print axioms fixed_residual_expansion
end Detector.Pauli
