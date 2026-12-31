import PeriodLevels
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Continuous unit-modulus characters of real time are energy shifts.
Differentiability of the character is a conclusion, not a hypothesis on
a common generator core. -/
open Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Periods
open Detector.Orbit Detector.Orbit.Seam Detector.Generator

open Detector.Spectral
namespace Character

theorem inverse (t E : ℝ) : wave t E * wave t (-E) = 1 := by
  unfold wave
  rw [← Complex.exp_add,mul_neg,Complex.ofReal_neg,neg_neg,neg_mul,neg_add_cancel,Complex.exp_zero]

theorem regular {f : ℝ → ℂ} (hc : Continuous f) (hz : f 0 = 1)
    (ha : ∀ t s, f (t+s) = f t * f s) :
    ∃ d : ℂ, ∀ t, HasDerivAt f (f t*d) t := by
  let A := fun t : ℝ => ∫ s in (0:ℝ)..t, f s
  have hp (t : ℝ) : HasDerivAt A (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hn : ∃ b, A b ≠ 0 := by
    by_contra! he
    have h0 : HasDerivAt A 0 0 := by
      rw [show A = fun _ => (0:ℂ) from funext he]
      exact hasDerivAt_const _ _
    exact one_ne_zero (hz.symm.trans ((hp 0).unique h0))
  obtain ⟨b,hb⟩ := hn
  have eq : f = fun s => (A (s+b)-A s)/A b := by
    funext s
    apply (eq_div_iff hb).mpr
    have hi : (∫ t in (0:ℝ)..b, f (s+t)) = f s * A b := by
      simp only [ha,A,intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_comp_add_left,add_zero] at hi
    rw [← hi,eq_sub_iff_add_eq,add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
  refine ⟨(f b-1)/A b,fun t => ?_⟩
  have h := (hp (t+b)).scomp (h := fun r : ℝ => r+b) t ((hasDerivAt_id' t).add_const b)
  simp only [one_smul] at h
  have hh := ((h.sub (hp t)).div_const (A b))
  change HasDerivAt (fun s => (A (s+b) - A s)/A b) _ _ at hh
  rw [← eq] at hh
  convert hh using 1
  rw [ha]; ring

theorem phase {f : ℝ → ℂ} (hc : Continuous f) (hz : f 0 = 1)
    (ha : ∀ t s, f (t+s) = f t * f s) (hu : ∀ t, ‖f t‖ = 1) :
    ∃ E : ℝ, ∀ t, f t = wave t E := by
  obtain ⟨d,hd⟩ := regular hc hz ha
  have hs : (fun t => ⟪f t,f t⟫) = fun _ : ℝ => (1:ℂ) := by
    funext t; rw [inner_self_eq_norm_sq_to_K,hu]; norm_num
  have h0 := (hd 0).inner ℂ (hd 0)
  rw [hs,hz,one_mul] at h0
  have h1 := h0.unique (hasDerivAt_const (0:ℝ) (1:ℂ))
  have dr : d.re = 0 := by
    have hr := congrArg Complex.re h1
    simp [RCLike.inner_apply] at hr
    linarith
  have de : d = (d.im:ℂ)*Complex.I := by
    simpa only [dr,Complex.ofReal_zero,zero_add] using (Complex.re_add_im d).symm
  have he (t : ℝ) : HasDerivAt (fun s => f s * wave s d.im) 0 t := by
    have hh := (hd t).mul (wave_deriv d.im t)
    convert hh using 1
    conv => rhs; lhs; lhs; rhs; rw [de]
    ring
  refine ⟨-d.im,fun t => ?_⟩
  have hx := is_const_of_deriv_eq_zero (fun s => (he s).differentiableAt)
    (fun s => (he s).deriv) t 0
  have hw : wave 0 d.im = 1 := by simp [wave]
  change f t * wave t d.im = f 0 * wave 0 d.im at hx
  rw [hz,hw,one_mul] at hx
  calc
    f t = f t * (wave t d.im * wave t (-d.im)) := by rw [inverse,mul_one]
    _ = wave t (-d.im) := by rw [← mul_assoc,hx,one_mul]

end Character
end Detector.Periods

#print axioms Detector.Periods.Character.inverse
#print axioms Detector.Periods.Character.regular
#print axioms Detector.Periods.Character.phase
