import MeasureAlgebra

open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Spectral
variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Rep
variable {M : Model X H} {f g : X → ℂ} {A B : H →L[ℂ] H}

theorem ae_eq (h : Rep M f A) (k : Rep M g B)
    (he : ∀ x, f =ᵐ[M.μ x] g) : A = B := by
  apply ContinuousLinearMap.ext
  intro x
  have he' : (fun z => ‖f z - g z‖^2) =ᵐ[M.μ x] (fun _ => (0:ℝ)) :=
    (he x).mono fun _ hh => by simp [hh]
  have hsq := (h.sub k).integral_sq x
  rw [integral_congr_ae he',integral_zero,ContinuousLinearMap.sub_apply] at hsq
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

theorem unique (h : Rep M f A) (k : Rep M f B) : A = B :=
  h.ae_eq k (fun _ => EventuallyEq.rfl)

theorem total (M : Model X H) (x : H) : (M.μ x).real Set.univ = ‖x‖^2 := by
  simpa [Measure.real] using ((one M).integral_sq x).symm

theorem op_bound (h : Rep M f A) (C : ℝ) (hc : 0 ≤ C) (hb : ∀ z, ‖f z‖ ≤ C)
    (x : H) : ‖A x‖ ≤ C * ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  rw [h.integral_sq,mul_pow,← total M]
  have hi := integral_mono_of_nonneg (μ := M.μ x)
    (f := fun z => ‖f z‖^2) (g := fun _ => C^2)
    (Eventually.of_forall fun _ => sq_nonneg _) (integrable_const _)
    (Eventually.of_forall fun z => pow_le_pow_left₀ (norm_nonneg _) (hb z) 2)
  simpa only [integral_const,smul_eq_mul,mul_comm] using hi

theorem strong_zero {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → X → ℂ} {L : ι → H →L[ℂ] H} (h : ∀ n, Rep M (F n) (L n))
    (x : H) (C : ℝ) (hb : ∀ᶠ n in l, ∀ᵐ z ∂M.μ x, ‖F n z‖ ≤ C)
    (hf : ∀ᵐ z ∂M.μ x, Tendsto (fun n => F n z) l (𝓝 0)) :
    Tendsto (fun n => ‖L n x‖) l (𝓝 0) := by
  have ht := tendsto_integral_filter_of_dominated_convergence (μ := M.μ x)
    (F := fun n z => ‖F n z‖^2) (f := fun _ => (0:ℝ)) (l := l) (fun _ => C^2)
    (Eventually.of_forall fun n => ((h n).meas.norm.pow_const 2).aestronglyMeasurable)
    (hb.mono fun n hn => hn.mono fun z hz => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hz 2)
    (integrable_const _)
    (hf.mono fun z hz => by simpa using hz.norm.pow 2)
  rw [integral_zero] at ht
  have he := ht.sqrt
  rw [Real.sqrt_zero] at he
  exact he.congr fun n => by rw [← (h n).integral_sq,Real.sqrt_sq (norm_nonneg _)]

#print axioms ae_eq
#print axioms unique
#print axioms total
#print axioms op_bound
#print axioms strong_zero
end Rep
end Detector.Spectral
