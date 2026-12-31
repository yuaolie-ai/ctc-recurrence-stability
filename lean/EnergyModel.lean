import EnergySymbols
import LatticeNec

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

/-- The pole of the inverse transform has zero mass for every vector.
The two conclusions hold for one and the same scalar measure family. -/
theorem energy_model (hk : AdjGraph K) (hu : ∀ y, K 0 y → y = 0) (P : Reg K 1) :
    ∃ M : Model (spectrum ℂ P.R) H, Rep M (fun z => z.val) P.R ∧
      ∀ x, ∀ᵐ z ∂M.μ x, (energy z.val:ℂ) ∈ spec K ∧
        (1+Complex.I*(energy z.val:ℂ))*z.val = 1 := by
  obtain ⟨M,hC,_⟩ := normal_model P.R (reg_normal hk hu P)
  have hr : Rep M (fun z => z.val) P.R := by
    have h := Rep.cont (M := M) ((ContinuousMap.id ℂ).restrict (spectrum ℂ P.R))
    rw [hC] at h
    exact h
  refine ⟨M,hr,fun x => ?_⟩
  filter_upwards [null_pole hr (reg_injective hu P) x] with z hz
  exact spec_pull hk hu P z.property hz

theorem wave_rep (M : Model X H) {e : X → ℝ} (hme : Measurable e) (t : ℝ) :
    ∃ A, Rep M (fun z => wave t (e z)) A :=
  (bounded_borel_rep M ((wave_meas t).comp hme) 1
    (fun z => (wave_unit t (e z)).le)).exists

theorem cut_rep (M : Model X H) {e : X → ℝ} (hme : Measurable e) (n : ℕ) :
    ∃ A, Rep M (fun z => if |e z| ≤ (n:ℝ) then (e z:ℂ) else 0) A :=
  (bounded_borel_rep M ((truncE_meas n).comp hme) n
    (fun z => truncE_bound n (e z))).exists

theorem generator_data (hG : Autonomous K G) : AdjGraph K ∧ (∀ y, K 0 y → y = 0) := by
  refine ⟨Detector.General.Affine.selfadjoint hG,fun y hy => ?_⟩
  have h := (hG.generator _ _).mp hy
  simp only [map_zero] at h
  exact (smul_eq_zero.mp (h.unique (hasDerivAt_const (0:ℝ) (0:H)))).resolve_left
    (neg_ne_zero.mpr Complex.I_ne_zero)

theorem reg_exists (hk : AdjGraph K) (hu : ∀ y, K 0 y → y = 0) :
    Nonempty (Reg K 1) := by
  obtain ⟨R,B,hg,he,hc⟩ := resolvent hk hu 1 one_ne_zero
  exact ⟨⟨R,B,hg,he,hc⟩⟩

#print axioms energy_model
#print axioms wave_rep
#print axioms cut_rep
#print axioms generator_data
#print axioms reg_exists
end Detector.Spectral
