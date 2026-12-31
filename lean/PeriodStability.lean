import PeriodSynthesis
import ReturnNull
/-! Connecting the axial criterion to the analytic instability theorem.
The scope of the parameter space is explicit. An imposed symmetry can
select a family in which the universal branch holds. -/
open Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Periods
open Detector.Orbit Detector.Orbit.Seam Detector.Generator

namespace Stability
open Axial Real Detector.General.AnalyticEndpoint MeasureTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D B : H → H → Prop} {G V : ℝ → H ≃ₗᵢ[ℂ] H}

variable {P ι : Type*}
    {O : ι → ℝ → H →L[ℂ] H} {T : ℝ}

/-- For one circuit corresponding to a full turn, in an already identified
frame. This implication needs no differentiability of the generator. -/
def Compatible (O : ι → ℝ → H →L[ℂ] H) (V G : ℝ → H ≃ₗᵢ[ℂ] H) (T : ℝ) : Prop :=
  Separates O ∧ Covariant O V ∧ (∀ i, O i (2*π) = O i 0) ∧ Observed O G (2*π/T)

theorem forced (ht : 0<T) (a : H) (ha : ‖a‖=1) (h : Compatible O V G T) :
    Scalar (G T) := by
  obtain ⟨hs,hv,hp,ho⟩ := h
  have he := statistics hs hv ho T
  rw [div_mul_cancel₀ _ ht.ne'] at he
  obtain ⟨z,_,hz⟩ := (up_to_phase _ _ a ha).mp he
  obtain ⟨w,hw⟩ := rotation a ha hs hv hp
  exact ⟨z*w,fun x => by rw [hz,hw,smul_smul]⟩

variable (U : P → ℝ → H ≃ₗᵢ[ℂ] H) (tests : P → ι → ℝ → H →L[ℂ] H)
    (rot : P → ℝ → H ≃ₗᵢ[ℂ] H)

def allowed (T : ℝ) : Set P := {p | Compatible (tests p) (rot p) (U p) T}

theorem containment (ht : 0<T) (a : H) (ha : ‖a‖=1) :
    allowed U tests rot T ⊆ {p | Scalar (U p T)} :=
  fun _ h => forced ht a ha h

theorem universal (ht : 0<T) (a : H) (ha : ‖a‖=1)
    (h : ∀ p, Compatible (tests p) (rot p) (U p) T) :
    ∀ p, Scalar (U p T) := fun p => forced ht a ha (h p)

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem instability_branch (ht : 0<T) (a : H) (ha : ‖a‖=1)
    (hc : ∀ x, Continuous (fun p => U p T x))
    (hl : ∀ x y p v, AnalyticOnNhd ℝ (fun t : ℝ => ⟪y,U (p+t • v) T x⟫) Set.univ)
    {w : P} (hw : ¬Scalar (U w T)) :
    interior (closure (allowed U tests rot T)) = ∅ ∧
    ∃ b : H, ‖b‖=1 ∧ IsOpen {p | ¬RayReturns (fun q => U q T) b p} ∧
      Dense {p | ¬RayReturns (fun q => U q T) b p} ∧
      ∀ p, ¬RayReturns (fun q => U q T) b p → ¬Compatible (tests p) (rot p) (U p) T := by
  rcases dichotomy (fun p => U p T) hc hl with h|⟨hcl,hi,b,hb,ho,hd⟩
  · exact (hw (h w)).elim
  refine ⟨?_,b,hb,ho,hd,?_⟩
  · have hs := interior_mono (closure_minimal (containment U tests rot ht a ha) hcl)
    change interior {p | Scalar (U p T)} = ∅ at hi
    rw [hi] at hs
    exact Set.eq_empty_of_subset_empty hs
  · intro p hn hp
    obtain ⟨z,hz⟩ := forced ht a ha hp
    exact hn ⟨z,hz b⟩

theorem null_branch [MeasurableSpace P] [BorelSpace P] [FiniteDimensional ℝ P]
    (μ : Measure P) [μ.IsAddHaarMeasure] [SFinite μ]
    (ht : 0<T) (a : H) (ha : ‖a‖=1)
    (hc : ∀ x, Continuous (fun p => U p T x))
    (hl : ∀ x y p v, AnalyticOnNhd ℝ (fun t : ℝ => ⟪y,U (p+t • v) T x⟫) Set.univ)
    {w : P} (hw : ¬Scalar (U w T)) :
    μ (allowed U tests rot T) = 0 := by
  exact measure_mono_null (containment U tests rot ht a ha)
    (null_returns μ (fun p => U p T) hc hl (w := w) hw).1

theorem gap_scan (E : ℝ) :
    (Scalar (Levels.U E π) ↔ Multiple 2 E) ∧
    (Scalar (Levels.U E (2*π)) ↔ Multiple 1 E) := by
  simp only [Levels.scalar_iff,wave_turns,Multiple]
  constructor
  · apply exists_congr
    intro n
    rw [show (n:ℝ)*(2*π) = π*((n:ℝ)*2) by ring]
    exact mul_right_inj' pi_ne_zero
  · apply exists_congr
    intro n
    rw [mul_one,mul_comm (n:ℝ) (2*π)]
    exact mul_right_inj' (by positivity : (2:ℝ)*π≠0)

end Stability
end Detector.Periods

#print axioms Detector.Periods.Stability.forced
#print axioms Detector.Periods.Stability.containment
#print axioms Detector.Periods.Stability.universal
#print axioms Detector.Periods.Stability.instability_branch
#print axioms Detector.Periods.Stability.null_branch
#print axioms Detector.Periods.Stability.gap_scan
