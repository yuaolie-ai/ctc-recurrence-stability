import StrongDyson

/-! Exact finite-order error for the integral equation on all real times.
The final factor is an isometric orbit. No time continuity in operator
norm is imposed, and no bound on the free Hamiltonian is used. -/
open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace Interval
noncomputable section
set_option maxHeartbeats 1400000
namespace Detector.General.Affine
open Detector.Instability
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : ℝ → H →L[ℂ] H} {M : ℝ} {y : ℝ → H} {x : H}

theorem volterra_step (hc : ∀ x, Continuous (fun t => G t x)) (hb : ∀ t, ‖G t‖ ≤ M)
    (hy : Continuous y) (he : ∀ t, y t = x + ∫ r in (0:ℝ)..t, G r (y r))
    (n : ℕ) (t : ℝ) :
    y t - (∑ k ∈ Finset.range (n+1), dysonCoeff G 0 k x t) =
    ∫ r in (0:ℝ)..t, G r (y r - ∑ k ∈ Finset.range n, dysonCoeff G 0 k x r) := by
  have h (k : ℕ) := strong_apply hc hb (coeff_cont hc hb 0 k x)
  have hi : Continuous (fun r => ∑ k ∈ Finset.range n, G r (dysonCoeff G 0 k x r)) :=
    continuous_finset_sum _ (fun k _ => h k)
  simp only [map_sub,map_sum]
  rw [intervalIntegral.integral_sub ((strong_apply hc hb hy).intervalIntegrable 0 t)
    (hi.intervalIntegrable 0 t),intervalIntegral.integral_finset_sum
      (f := fun k r => G r (dysonCoeff G 0 k x r)) (fun k _ => (h k).intervalIntegrable 0 t)]
  rw [he t,Finset.sum_range_succ']
  simp only [dysonCoeff]
  abel

theorem volterra_error (hc : ∀ x, Continuous (fun t => G t x)) (hM : ∀ t, ‖G t‖ ≤ M)
    (hy : Continuous y) (he : ∀ t, y t = x + ∫ r in (0:ℝ)..t, G r (y r))
    (hn : ∀ t, ‖y t‖ = ‖x‖) (n : ℕ) (t : ℝ) :
    ‖y t - ∑ k ∈ Finset.range n, dysonCoeff G 0 k x t‖ ≤
      (M * |t-0|)^n / (n.factorial:ℝ) * ‖x‖ := by
  induction n generalizing t with
  | zero => simp [hn]
  | succ n ih =>
    have hM0 := (norm_nonneg (G (0:ℝ))).trans (hM (0:ℝ))
    rw [volterra_step hc hM hy he, intervalIntegral.norm_integral_eq_norm_integral_uIoc]
    calc
      _ ≤ ∫ s in Ι (0:ℝ) t, M * ((M * |s-(0:ℝ)|)^n / (n.factorial : ℝ) * ‖x‖) := by
        refine MeasureTheory.norm_integral_le_of_norm_le
          (Continuous.integrableOn_uIoc (by fun_prop)) (Eventually.of_forall ?_)
        intro s
        exact ((G s).le_opNorm _).trans <|
          (mul_le_mul_of_nonneg_right (hM s) (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_left (ih s) hM0)
      _ = _ := by
        simp_rw [mul_pow, div_eq_mul_inv, mul_assoc, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_mul_const, integral_pow_abs_sub_uIoc, div_eq_mul_inv,
          pow_succ' M, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv, mul_assoc]

theorem volterra_sum (hc : ∀ x, Continuous (fun t => G t x)) (hb : ∀ t, ‖G t‖ ≤ M)
    (hy : Continuous y) (he : ∀ t, y t = x + ∫ r in (0:ℝ)..t, G r (y r))
    (hn : ∀ t, ‖y t‖ = ‖x‖) (t : ℝ) :
    HasSum (fun n => dysonCoeff G 0 n x t) (y t) := by
  have hs := dysonCoeff_summable hb 0 x t
  apply hs.hasSum_iff.mpr
  apply tendsto_nhds_unique hs.hasSum.tendsto_sum_nat
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (((Real.summable_pow_div_factorial (M * |t-0|)).mul_right ‖x‖).tendsto_atTop_zero)
  rw [norm_sub_rev]
  exact volterra_error hc hb hy he hn n t

#print axioms volterra_step
#print axioms volterra_error
#print axioms volterra_sum
end Detector.General.Affine
