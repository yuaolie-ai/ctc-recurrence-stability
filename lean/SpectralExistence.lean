import SpectralResolution
import LatPvmSupport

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

theorem push_resolution (hG : Autonomous K G) (P : Reg K 1)
    {M : Model X H} {r : X → ℂ} {e : X → ℝ} (hR : Rep M r P.R)
    (hme : Measurable e)
    (he : ∀ x, ∀ᵐ z ∂M.μ x, (1 + Complex.I*(e z:ℂ))*r z = 1)
    (hs : ∀ x, ∀ᵐ z ∂M.μ x, (e z:ℂ) ∈ spec K) :
    ∃ Q L, Resolves K G Q (fun x => (M.μ x).map e) L := by
  obtain ⟨hk,hu⟩ := generator_data hG
  obtain ⟨Q,hQ⟩ := projection_law M e hme
  choose L hL using cut_rep M hme
  have hl := cut_graph hk P hR he hL
  have hw := dynamics_rep hG P hR (wave_rep M hme) he
  have hm : Measurable (fun t : ℝ => t^2) := measurable_id.pow_const _
  refine ⟨Q,L,⟨fun _ => inferInstance,?_,?_,pvm_support hk hu P hR he hs hme Q hQ,
    fun _ hf hb => borel_integral M hme hf hb,fun s h => integral_proj M hme s h (hQ s h),
    ?_,?_,hl,?_,?_⟩⟩
  · intro s h x
    rw [proj_norm _ (hme h) (hQ s h) x,Measure.real,Measure.map_apply hme h]
    rfl
  · intro x
    exact (ae_map_iff hme.aemeasurable (real_spec_closed hk hu).measurableSet).mpr (hs x)
  · intro t x
    rw [integral_map hme.aemeasurable (wave_meas t).aestronglyMeasurable]
    exact (hw t).expectation x
  · intro n x
    rw [integral_map hme.aemeasurable (truncE_meas n).aestronglyMeasurable]
    exact (hL n).expectation x
  · intro x
    rw [integrable_map_measure hm.aestronglyMeasurable hme.aemeasurable]
    exact domain_moment hL hl hme x
  · intro x y hy
    rw [integral_map hme.aemeasurable hm.aestronglyMeasurable]
    exact norm_moment hL hl hme hy

/-- The resolution exists without any prior spectral data. -/
theorem spectral_existence (hG : Autonomous K G) : ∃ Q ν L, Resolves K G Q ν L := by
  obtain ⟨hk,hu⟩ := generator_data hG
  obtain ⟨P⟩ := reg_exists hk hu
  obtain ⟨M,hr,h⟩ := energy_model hk hu P
  let e := fun z : spectrum ℂ P.R => energy z.val
  have hm : Measurable e := energy_measurable.comp measurable_subtype_coe
  obtain ⟨Q,L,hQL⟩ := push_resolution hG P hr hm
    (fun x => (h x).mono fun _ a => a.2) (fun x => (h x).mono fun _ a => a.1)
  exact ⟨Q,_,L,hQL⟩

#print axioms push_resolution
#print axioms spectral_existence
end Detector.Spectral
