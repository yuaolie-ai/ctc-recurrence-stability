import OrbitFlow
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Ring.Periodic
/-! Only one positive return is needed. The least return and all the periods
are deduced. Positivity of proper speed is tested at a single event. -/
open Filter Topology
noncomputable section
set_option maxHeartbeats 1000000
namespace Detector.Orbit
variable {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Flow
variable (F : Flow M E) {g : M → MetricForm E} {x : M} {L : ℝ}
def returns (x : M) := {s : ℝ | 0 < s ∧ F.act s x = x}

theorem positive_gap (hx : F.speed x ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ F.returns x, δ ≤ s := by
  have hv : HasDerivAt (fun s => F.coord x (F.act s x)) (F.speed x) 0 :=
    (F.temporal x).hasDerivAt
  have hn := eventually_nhdsWithin_iff.mp (hv.eventually_ne (c := 0) hx)
  obtain ⟨δ,hd,hu⟩ := Metric.eventually_nhds_iff.mp hn
  refine ⟨δ,hd,?_⟩
  rintro s ⟨hs,he⟩
  by_contra! h
  have ht : dist s 0 < δ := by rwa [Real.dist_eq,sub_zero,abs_of_pos hs]
  exact hu ht (show s ∈ ({0} : Set ℝ)ᶜ from hs.ne') (by rw [he,F.center])

theorem least_return [T1Space M] (hx : F.speed x ≠ 0) (hr : (F.returns x).Nonempty) :
    ∃ L, IsLeast (F.returns x) L := by
  obtain ⟨δ,hd,hu⟩ := F.positive_gap hx
  obtain ⟨p,hp⟩ := hr
  have hc := (isCompact_Icc (a := δ) (b := p)).inter_right
    (isClosed_singleton (x := x) |>.preimage (F.time x))
  obtain ⟨L,⟨⟨hδ,hle⟩,he⟩,hm⟩ := hc.exists_isLeast ⟨p,⟨hu p hp,le_rfl⟩,hp.2⟩
  refine ⟨L,⟨hd.trans_le hδ,he⟩,?_⟩
  intro s hs
  rcases le_total s p with h|h
  · exact hm ⟨⟨hu s hs,h⟩,hs.2⟩
  · exact hle.trans h

theorem closed_iff (x : M) (L : ℝ) :
    F.act L x = x ↔ Function.Periodic (fun t => F.act t x) L := by
  constructor
  · intro h t
    simp only [F.add,h]
  · intro h
    simpa only [zero_add,F.zero] using h 0

theorem all_periods (hL : IsLeast (F.returns x) L) (s : ℝ) :
    F.act s x = x ↔ ∃ n : ℤ, s = (n:ℝ)*L := by
  have hp : 0 < L := hL.1.1
  have h := (F.closed_iff x L).mp hL.1.2
  constructor
  · intro hs
    let n := ⌊s/L⌋
    have he : F.act (s-(n:ℝ)*L) x = x := ((h.int_mul n).sub_eq s).trans hs
    have h1 : (n:ℝ)*L ≤ s := (le_div_iff₀ hp).mp (Int.floor_le _)
    have h2 : s < ((n:ℝ)+1)*L := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
    refine ⟨n,le_antisymm ?_ h1⟩
    by_contra! hh
    have hh' := hL.2 (show s-(n:ℝ)*L ∈ F.returns x from ⟨sub_pos.mpr hh,he⟩)
    linarith
  · rintro ⟨n,rfl⟩
    exact (F.closed_iff x _).mpr (h.int_mul n)

def lapse (g : M → MetricForm E) (x : M) := Real.sqrt (-g x (F.speed x) (F.speed x))

theorem proper_period (hk : F.Killing g) (hx : g x (F.speed x) (F.speed x) < 0)
    (hL : IsLeast (F.returns x) L) :
    (∀ t, g (F.act t x) (F.speed (F.act t x)) (F.speed (F.act t x)) < 0) ∧
    (∫ t in (0:ℝ)..L, F.lapse g (F.act t x)) = L * F.lapse g x ∧
    0 < L * F.lapse g x ∧
    IsLeast {τ : ℝ | 0 < τ ∧ F.act (τ / F.lapse g x) x = x} (L * F.lapse g x) := by
  have ha : 0 < F.lapse g x := Real.sqrt_pos.2 (neg_pos.mpr hx)
  have hp : 0 < L * F.lapse g x := mul_pos hL.1.1 ha
  refine ⟨fun t => (F.constant_norm hk x t).trans_lt hx,?_,hp,⟨hp,?_⟩,?_⟩
  · have h : (fun t => F.lapse g (F.act t x)) = fun _ : ℝ => F.lapse g x := by
      funext t
      simp only [lapse,F.constant_norm hk]
    rw [h,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  · rw [mul_div_cancel_right₀ _ ha.ne']
    exact hL.1.2
  · rintro τ ⟨ht,he⟩
    exact (le_div_iff₀ ha).mp (hL.2 ⟨div_pos ht ha,he⟩)

theorem clock [T1Space M] (hk : F.Killing g) (hx : g x (F.speed x) (F.speed x) < 0)
    (hr : (F.returns x).Nonempty) :
    ∃ L, IsLeast (F.returns x) L ∧ (∀ s, F.act s x = x ↔ ∃ n : ℤ, s = (n:ℝ)*L) ∧
      (∫ t in (0:ℝ)..L, F.lapse g (F.act t x)) = L * F.lapse g x ∧
      0 < L * F.lapse g x ∧
      IsLeast {τ : ℝ | 0 < τ ∧ F.act (τ / F.lapse g x) x = x} (L * F.lapse g x) := by
  have hn : F.speed x ≠ 0 := by
    intro h; simp [h] at hx
  obtain ⟨p,hp⟩ := F.least_return hn hr
  exact ⟨p,hp,F.all_periods hp,(F.proper_period hk hx hp).2⟩

theorem unit_tangent (hk : F.Killing g) (hx : g x (F.speed x) (F.speed x) < 0) (τ : ℝ) :
    let y := F.act (τ / F.lapse g x) x
    HasDerivAt (fun r => F.coord y (F.act (r / F.lapse g x) x))
      ((F.lapse g x)⁻¹ • F.speed y) τ ∧
    g y ((F.lapse g x)⁻¹ • F.speed y) ((F.lapse g x)⁻¹ • F.speed y) = -1 := by
  intro y
  constructor
  · simpa only [Function.comp_def,one_div] using
      (F.tangent x (τ / F.lapse g x)).scomp (h := fun r : ℝ => r / F.lapse g x)
        τ ((hasDerivAt_id' τ).div_const (F.lapse g x))
  · have ha : F.lapse g x ^ 2 = -g x (F.speed x) (F.speed x) :=
      Real.sq_sqrt (neg_pos.mpr hx).le
    have hn : F.lapse g x ≠ 0 := (Real.sqrt_pos.2 (neg_pos.mpr hx)).ne'
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,y,F.constant_norm hk]
    field_simp
    nlinarith
end Flow
end Detector.Orbit

#print axioms Detector.Orbit.Flow.positive_gap
#print axioms Detector.Orbit.Flow.least_return
#print axioms Detector.Orbit.Flow.closed_iff
#print axioms Detector.Orbit.Flow.all_periods
#print axioms Detector.Orbit.Flow.proper_period
#print axioms Detector.Orbit.Flow.clock
#print axioms Detector.Orbit.Flow.unit_tangent
