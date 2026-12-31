import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# From entire ray expansions to global density

A convergent power series on the whole real line gives real analyticity.
On each detected ray, a nonzero transition for small couplings then excludes
intervals or finite accumulation points of zeros even far from the origin.
No analytic dependence on the entire parameter space is assumed.
-/

open Filter Topology
noncomputable section
namespace Detector.Instability

/-- The power series may have complex coefficients and a real variable.
Convergence at each nonnegative radius bounds its terms there. -/
theorem analytic_of_ray_series {g : ℝ → ℂ} {a : ℕ → ℂ}
    (hs : ∀ t : ℝ, HasSum (fun n => (t : ℂ)^n * a n) (g t)) :
    AnalyticOnNhd ℝ g Set.univ := by
  let p : FormalMultilinearSeries ℝ ℝ ℂ :=
    fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (a n)
  have hr : p.radius = ⊤ := by
    apply ENNReal.eq_top_of_forall_nnreal_le
    intro r
    obtain ⟨C, hC⟩ := (hs (r : ℝ)).summable.tendsto_atTop_zero.norm.bddAbove_range
    apply p.le_radius_of_bound C
    intro n
    have hb := hC (Set.mem_range_self n)
    change ‖((r : ℝ) : ℂ)^n * a n‖ ≤ C at hb
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r.coe_nonneg,
      mul_comm] at hb
    simpa only [p, ContinuousMultilinearMap.norm_mkPiRing] using hb
  have hp : HasFPowerSeriesOnBall g p 0 ⊤ := by
    refine ⟨hr.ge, by simp, ?_⟩
    intro t _
    rw [zero_add]
    apply (hs t).congr_fun
    intro n
    simp [p, ContinuousMultilinearMap.mkPiRing_apply, Complex.real_smul]
  exact fun t _ => hp.analyticAt_of_mem (edist_lt_top t 0)

/-- The zeros of an analytic ray with a nonzero response near zero are
isolated everywhere, including at arbitrary nonzero couplings. -/
theorem eventually_ray_ne_at {g : ℝ → ℂ}
    (ha : AnalyticOnNhd ℝ g Set.univ)
    (hr : ∀ᶠ t in 𝓝[≠] (0 : ℝ), g t ≠ 0) (s : ℝ) :
    ∀ᶠ t in 𝓝[≠] s, g t ≠ 0 := by
  rcases (ha s (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with hz | hn
  · have heq : g = (fun _ => 0) := ha.eq_of_eventuallyEq analyticOnNhd_const hz
    obtain ⟨t, ht⟩ := hr.exists
    exact (ht (congrFun heq t)).elim
  · exact hn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D : Set E} {f : E → ℂ}

/-- A dense family of analytic rays with a local witness suffices for a
global density statement. There is no uniform smallness requirement. -/
theorem dense_of_analytic_rays (hd : Dense D)
    (hr : ∀ V ∈ D, ∀ᶠ t in 𝓝[≠] (0 : ℝ), f (t • V) ≠ 0)
    (ha : ∀ V ∈ D, AnalyticOnNhd ℝ (fun t : ℝ => f (t • V)) Set.univ) :
    Dense {V | f V ≠ 0} := by
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨V, hV, hD⟩ := dense_iff_inter_open.mp hd U hU hne
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] (1 : ℝ)) (𝓝 (1 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have htV : Tendsto (fun t : ℝ => t • V) (𝓝[≠] (1 : ℝ)) (𝓝 V) := by
    simpa only [one_smul] using ht.smul_const V
  have hu : ∀ᶠ t in 𝓝[≠] (1 : ℝ), t • V ∈ U :=
    htV.eventually (eventually_mem_set.mpr (hU.mem_nhds hV))
  obtain ⟨t, hmem, hfail⟩ :=
    (hu.and (eventually_ray_ne_at (ha V hD) (hr V hD) 1)).exists
  exact ⟨t • V, hmem, hfail⟩

/-- Combining ray analyticity from series with global density. -/
theorem dense_of_ray_series (hd : Dense D)
    (hr : ∀ V ∈ D, ∀ᶠ t in 𝓝[≠] (0 : ℝ), f (t • V) ≠ 0)
    (hs : ∀ V ∈ D, ∃ a : ℕ → ℂ, ∀ t : ℝ,
      HasSum (fun n => (t : ℂ)^n * a n) (f (t • V))) :
    Dense {V | f V ≠ 0} := by
  refine dense_of_analytic_rays hd hr ?_
  intro V hV
  obtain ⟨_, h⟩ := hs V hV
  exact analytic_of_ray_series h

#print axioms analytic_of_ray_series
#print axioms eventually_ray_ne_at
#print axioms dense_of_analytic_rays
#print axioms dense_of_ray_series

end Detector.Instability
