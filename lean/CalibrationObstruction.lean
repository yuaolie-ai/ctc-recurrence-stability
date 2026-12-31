import PulseAccuracy
import ControlledFlow

/-! A robust single-input no-return test. The outgoing program may
change arbitrarily. It need not remain independent of the target in
the actual evolution; the error is a norm on the joint state. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Autonomy
open Detector.Pulse Detector.Programming
variable {C H K : Type*}
  [NormedAddCommGroup C] [InnerProductSpace ℂ C]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  (B : Probe H) (p : Gate B.T) {a b : H}

theorem returning_error (P : Processor C H K) (u v : C) (hv : ‖v‖ = 1)
    (ho : ⟪b,a⟫ = 0) (hb : ‖b‖ = 1)
    (base : ∃ z : ℂ, z ≠ 0 ∧ B.G B.T a = z • a)
    (c : ℝ) (w : ℂ) (hw : ‖w‖ = 1)
    (ret : ∃ z : ℂ, P.W (P.J u a) = z • P.J u a) :
    ‖⟪b,B.U p c a⟫‖ ≤ ‖P.W (P.J u a) - P.J v (w • B.total p c a)‖ := by
  obtain ⟨z,hz,h⟩ := base
  obtain ⟨r,hr⟩ := ret
  have horth : ⟪B.G B.T b,a⟫ = 0 := by
    have hm := (B.G B.T).inner_map_map b a
    rw [h,inner_smul_right,ho] at hm
    exact (mul_eq_zero.mp hm).resolve_left hz
  have hh := norm_inner_le_norm (𝕜 := ℂ) (P.J v (B.G B.T b))
    (P.W (P.J u a) - P.J v (w • B.total p c a))
  rw [P.product_unit hv ((B.G B.T).norm_map b |>.trans hb),one_mul] at hh
  refine le_trans (le_of_eq ?_) hh
  rw [hr,inner_sub_right,inner_smul_right,P.product,P.product,horth,mul_zero,mul_zero,
    zero_sub,norm_neg,inner_self_eq_norm_sq_to_K,hv,inner_smul_right]
  have he : ⟪B.G B.T b,B.total p c a⟫ = ⟪b,B.U p c a⟫ :=
    (B.G B.T).inner_map_map b (B.U p c a)
  simp [he,norm_mul,hw]

/-- Calibration to less than half the linear response is sufficient.
Only the single input a is tested. The actual W is fixed for all c. -/
theorem calibrated (P : Processor C H K)
    (ho : ⟪b,a⟫ = 0) (hb : ‖b‖ = 1)
    (base : ∃ z : ℂ, z ≠ 0 ∧ B.G B.T a = z • a)
    (hk : ⟪b,B.K p a⟫ ≠ 0) :
    ∀ᶠ c in 𝓝[≠] (0:ℝ), ∀ u v : C, ‖v‖ = 1 → ∀ w : ℂ, ‖w‖ = 1 →
      ‖P.W (P.J u a) - P.J v (w • B.total p c a)‖ < ‖⟪b,B.K p a⟫‖ / 2 * |c| →
        ¬ ∃ z : ℂ, P.W (P.J u a) = z • P.J u a := by
  filter_upwards [response B p ho hk] with c hc
  intro u v hv w hw he hr
  exact (not_lt_of_le (hc.trans (returning_error B p P u v hv ho hb base c w hw hr))) he

#print axioms returning_error
#print axioms calibrated
end Detector.Autonomy
