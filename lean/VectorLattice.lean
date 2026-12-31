import UnboundedSpectralTheorem

/-! The single-input condition involves its own vector measure.
The all-input criterion instead constrains the full spectrum. -/

open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Spectral
variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open Detector.Generator Detector.Stone
variable {K : H → H → Prop} {G : ℝ → H ≃ₗᵢ[ℂ] H}

theorem Rep.zero_on_vector {M : Model X H} {f : X → ℂ} {A : H →L[ℂ] H}
    (h : Rep M f A) (x : H) : A x = 0 ↔ ∀ᵐ z ∂M.μ x, f z = 0 := by
  rw [← norm_eq_zero,← sq_eq_zero_iff,h.integral_sq,
    integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (h.square_integrable x)]
  constructor
  · intro he
    exact he.mono fun _ hz => norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  · intro he
    exact he.mono fun _ hz => by simp [hz]

theorem Resolves.vector_grid {P : PVM H} {ν : H → Measure ℝ} {L : ℕ → H →L[ℂ] H}
    (a : Resolves K G P ν L) (hG : Autonomous K G) {T : ℝ} (ht : 0 < T)
    (θ : ℝ) (x : H) :
    G T x = wave 1 θ • x ↔ ∀ᵐ (v : ℝ) ∂ν x, (v:ℂ) ∈ grid T θ := by
  obtain ⟨hk,hu⟩ := generator_data hG
  obtain ⟨R⟩ := reg_exists hk hu
  obtain ⟨M,hr,h⟩ := energy_model hk hu R
  let e := fun z : spectrum ℂ R.R => energy z.val
  have hm : Measurable e := energy_measurable.comp measurable_subtype_coe
  have he : ∀ x, ∀ᵐ z ∂M.μ x, (1+Complex.I*(e z:ℂ))*z.val = 1 :=
    fun v => (h v).mono fun _ u => u.2
  obtain ⟨Q,N,b⟩ := push_resolution hG R hr hm he
    (fun v => (h v).mono fun _ u => u.1)
  have hw := dynamics_rep hG R hr (wave_rep M hm) he T
  have eq := (hw.sub ((Rep.one M).scale (wave 1 θ))).zero_on_vector x
  rw [a.measure_unique b]
  simp_rw [← wave_iff ht θ]
  rw [ae_map_iff hm.aemeasurable (measurableSet_eq_fun (wave_meas T) measurable_const)]
  simpa only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,LinearIsometryEquiv.coe_coe,sub_eq_zero,mul_one] using eq

theorem Resolves.full_grid {P : PVM H} {ν : H → Measure ℝ} {L : ℕ → H →L[ℂ] H}
    (a : Resolves K G P ν L) (hG : Autonomous K G) {T : ℝ} (ht : 0 < T) (θ : ℝ) :
    (∀ x, ∀ᵐ (v : ℝ) ∂ν x, (v:ℂ) ∈ grid T θ) ↔ spec K ⊆ grid T θ := by
  simp_rw [← a.vector_grid hG ht θ]
  exact return_iff_grid hG ht θ

#print axioms Rep.zero_on_vector
#print axioms Resolves.vector_grid
#print axioms Resolves.full_grid
end Detector.Spectral
