import StoneExistence

open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Spectral
variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure Model (X : Type) [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)
  μ : H → Measure X
  finite : ∀ x, IsFiniteMeasure (μ x)
  normSq : ∀ (f : C(X,ℂ)) x, ‖ρ f x‖^2 = ∫ z, ‖f z‖^2 ∂μ x

attribute [instance] Model.finite

variable {M : Model X H}
inductive Rep (M : Model X H) : (X → ℂ) → (H →L[ℂ] H) → Prop
  | cont (f : C(X,ℂ)) : Rep M f (M.ρ f)
  | lim {f : X → ℂ} {A : H →L[ℂ] H} (g : ℕ → X → ℂ) (B : ℕ → H →L[ℂ] H)
      (h : ∀ n, Rep M (g n) (B n)) (C : ℝ) (hb : ∀ n z, ‖g n z‖ ≤ C)
      (hf : ∀ z, Tendsto (fun n => g n z) atTop (𝓝 (f z)))
      (ha : ∀ x, Tendsto (fun n => B n x) atTop (𝓝 (A x))) : Rep M f A

namespace Rep
variable {f g : X → ℂ} {A B : H →L[ℂ] H}

omit [BorelSpace X] in
theorem bound (h : Rep M f A) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖f z‖ ≤ C := by
  induction h with
  | cont f => exact ⟨‖f‖,norm_nonneg _,fun z => f.norm_coe_le_norm z⟩
  | lim g B h C hb hf ha _ =>
    exact ⟨|C|,abs_nonneg _,fun z => le_of_tendsto (hf z).norm
      (Eventually.of_forall fun n => (hb n z).trans (le_abs_self C))⟩

theorem meas (h : Rep M f A) : Measurable f := by
  induction h with
  | cont f => exact f.continuous.measurable
  | lim g B h C hb hf ha ih =>
    exact measurable_of_tendsto_metrizable' atTop ih (tendsto_pi_nhds.mpr hf)

theorem integral_sq (h : Rep M f A) (x : H) :
    ‖A x‖^2 = ∫ z, ‖f z‖^2 ∂M.μ x := by
  induction h with
  | cont f => exact M.normSq f x
  | @lim f A g B h C hb hf ha ih =>
    have hl := tendsto_integral_of_dominated_convergence (μ := M.μ x)
      (F := fun n z => ‖g n z‖^2) (f := fun z => ‖f z‖^2) (fun _ => C^2)
      (fun n => ((h n).meas.norm.pow_const 2).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hb n z) _)
      (Eventually.of_forall fun z => (hf z).norm.pow 2)
    exact tendsto_nhds_unique (((ha x).norm.pow 2).congr (fun n => ih n)) hl

omit [BorelSpace X] in
theorem one (M : Model X H) : Rep M (fun _ => 1) 1 := by
  simpa only [map_one] using cont (M := M) (1:C(X,ℂ))

omit [BorelSpace X] in
theorem zero (M : Model X H) : Rep M (fun _ => 0) 0 := by
  simpa only [map_zero] using cont (M := M) (0:C(X,ℂ))

#print axioms bound
#print axioms meas
#print axioms integral_sq
#print axioms one
#print axioms zero
end Rep
end Detector.Spectral
