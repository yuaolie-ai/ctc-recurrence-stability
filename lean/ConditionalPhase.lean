import EndpointPhase

/-! A spin-diagonal linear field coupling. The two one-period action
formulas from completing the square are explicit inputs, allowing a
phase split first appearing at second order. -/
open Filter Topology Detector.Return Detector.Resonant
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.General

theorem shift_punctured (η A : ℝ) (hA : 0 < A) :
    Tendsto (fun c : ℝ => A * ((η+c)^2 - η^2)) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  have ht : Tendsto (fun c : ℝ => c) (𝓝[≠] (0:ℝ)) (𝓝 (0:ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hne : ∀ᶠ c in 𝓝[≠] (0:ℝ), c ≠ 0 := eventually_mem_nhdsWithin
  have hf : ∀ᶠ c in 𝓝[≠] (0:ℝ), 2*η + c ≠ 0 := by
    by_cases h : η = 0
    · simpa only [h,mul_zero,zero_add] using hne
    · have h2 : 2*η + 0 ≠ 0 := by simpa using h
      exact (ht.const_add (2*η)).eventually_ne h2
  refine ⟨?_,?_⟩
  · have h : Continuous (fun c : ℝ => A * ((η+c)^2 - η^2)) := by fun_prop
    simpa using (h.tendsto 0).comp ht
  · filter_upwards [hne,hf] with c hc hd
    change A * ((η+c)^2 - η^2) ≠ 0
    rw [show (η+c)^2 - η^2 = c * (2*η+c) by ring]
    exact mul_ne_zero hA.ne' (mul_ne_zero hc hd)

theorem linear_field_phase_gap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {κ : Type*} (basis : HilbertBasis κ ℂ H) {x y : H}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x,y⟫ = 0)
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (η A : ℝ) (hA : 0 < A) (z : ℂ) (hz : z ≠ 0)
    (hu : ∀ c, U c x = (z * Complex.exp (Complex.I * ((A*(η+c)^2:ℝ):ℂ))) • x)
    (hv : ∀ c, U c y = (z * Complex.exp (Complex.I * ((A*η^2:ℝ):ℂ))) • y) :
    ∀ᶠ c in 𝓝[≠] (0:ℝ), singularGap basis (plus x y) (U c) = 1/2 ∧
      ¬ ∃ w : ℂ, ∀ v, U c v = w • v := by
  apply split_gap basis hx hy hxy U
    (fun c => z * Complex.exp (Complex.I * ((A*(η+c)^2:ℝ):ℂ))) _
    (fun _ => mul_ne_zero hz (Complex.exp_ne_zero _)) hu _ (shift_punctured η A hA)
  intro c
  rw [hv,mul_assoc,← Complex.exp_add]
  congr 3
  push_cast
  ring

#print axioms shift_punctured
#print axioms linear_field_phase_gap
end Detector.General
