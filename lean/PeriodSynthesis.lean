import PeriodBridge
import PeriodConverse
import PeriodProbes
/-! Section 2.5. The physical input is equality of measurement statistics
in one coherent sector, with a fixed comparison convention. The proof
does not assume scalar return or the desired generator identity. -/
open Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Periods
open Detector.Orbit Detector.Orbit.Seam Detector.Generator

namespace Axial
open Real Detector.Spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D B : H → H → Prop} {G V : ℝ → H ≃ₗᵢ[ℂ] H}

variable {ι : Type*} {O : ι → ℝ → H →L[ℂ] H}

theorem total_phase {T c β : ℝ} (ht : 0<T)
    (hh : ∀ t x, G t x = wave t c • V ((2*π/T)*t) x)
    (hb : ∀ x, V (2*π) x = Complex.exp ((β:ℂ)*Complex.I) • x) (x : H) :
    G T x = Complex.exp (-((T*c-β : ℝ):ℂ)*Complex.I) • x := by
  rw [hh,div_mul_cancel₀ _ ht.ne',hb,smul_smul,wave,← Complex.exp_add]
  push_cast
  congr 2
  ring

theorem gavassino [CompleteSpace H] {J : H → H → Prop} {T : ℝ} (ht : 0<T)
    (u : Autonomous D G) (v : Autonomous (fun x y => J x (-y)) V)
    (a : H) (ha : ‖a‖=1) (sep : Separates O) (hc : Covariant O V)
    (single : ∀ i, O i (2*π) = O i 0) (readout : Observed O G (2*π/T)) :
    ∃ c β : ℝ, (∀ t x, G t x = wave t c • V ((2*π/T)*t) x) ∧
      (∀ x y, J x y ↔ D x ((c:ℂ) • x - ((2*π/T:ℝ):ℂ) • y)) ∧
      (∀ x, (∃ y, J x y) ↔ ∃ z, D x z) ∧
      (∀ x, V (2*π) x = Complex.exp ((β:ℂ)*Complex.I) • x) ∧
      (∀ x, G T x = Complex.exp (-((T*c-β:ℝ):ℂ)*Complex.I) • x) ∧
      Scalar (G T) ∧ spec D ⊆ grid T (T*c-β) ∧
      Symmetry.Implements G (2*π) (T/(2*π)) := by
  obtain ⟨c,hh⟩ := identified u v a ha sep hc readout
  obtain ⟨β,hb⟩ := (scalar_phase a ha _).mp (rotation a ha sep hc single)
  have hfin := total_phase ht hh hb
  have hs : Scalar (G T) := ⟨_,hfin⟩
  have hk : 2*π/T ≠ 0 := by positivity
  refine ⟨c,β,hh,(equivalence u v hk c).mp hh,domains u v hk hh,hb,hfin,hs,
    (paper_lattice u ht _).mp hfin,?_⟩
  rw [Symmetry.descent u,mul_div_cancel₀ _ (by positivity : 2*π≠0)]
  exact hs

theorem period_test [CompleteSpace H] {J : H → H → Prop} {T q : ℝ}
    (ht : 0<T) (u : Autonomous D G) (v : Autonomous (fun x y => J x (-y)) V)
    (a : H) (ha : ‖a‖=1) (sep : Separates O) (hc : Covariant O V)
    (single : ∀ i, O i (2*π) = O i 0) (readout : Observed O G (2*π/T))
    (hq : IsLeast {t | 0<t ∧ Scalar (G t)} q) :
    ∃ n : ℕ, 0<n ∧ T=(n:ℝ)*q := by
  obtain ⟨_,_,_,_,_,_,_,hs,_,_⟩ := gavassino ht u v a ha sep hc single readout
  exact (one_circuit u a ha hq ht).mp hs

open Levels
theorem figure_incompatible {V : ℝ → Q ≃ₗᵢ[ℂ] Q} {O : ι → ℝ → Q →L[ℂ] Q}
    (sep : Separates O) (hc : Covariant O V) (single : ∀ i, O i (2*π) = O i 0) :
    ¬Observed O (U (2/3)) 1 := by
  intro readout
  have he := statistics sep hc readout (2*π)
  rw [one_mul] at he
  obtain ⟨z,_,hz⟩ := (up_to_phase _ _ input ports.1).mp he
  obtain ⟨w,hw⟩ := rotation input ports.1 sep hc single
  exact Figure.first_two.2.2.2.2.1 ⟨z*w,fun x => by rw [hz,hw,smul_smul]⟩

theorem half_turn_model :
    ∃ O : Q → ℝ → Q →L[ℂ] Q, Separates O ∧ Covariant O (U 1) ∧
      (∀ i, O i (2*π) = O i 0) ∧ Observed O (U 1) 1 ∧
      Scalar (U 1 (2*π)) ∧ ¬Scalar (U 1 π) ∧ ⟪U 1 π input,input⟫=0 := by
  obtain ⟨_,hw,_,hn,ho⟩ := Symmetry.half_turn
  have hs : Scalar (U 1 (2*π)) := ⟨1,fun x => by rw [hw,one_smul]⟩
  exact ⟨_,test_separates (dynamics 1),test_covariant (dynamics 1),
    (test_period (dynamics 1) input ports.1).mpr hs,
    test_observed (dynamics 1),hs,hn,ho⟩

theorem missing_separation :
    ∃ O : Unit → ℝ → Q →L[ℂ] Q, Covariant O (U 1) ∧
      (∀ i, O i (2*π) = O i 0) ∧ Observed O (U (2/3)) 1 ∧
      ¬Separates O ∧ ¬Scalar (U (2/3) (2*π)) := by
  obtain ⟨O,hc,hp,ho⟩ := insufficient (U (2/3)) (U 1) 1
  exact ⟨O,hc,hp,ho,fun h => figure_incompatible h hc hp ho,Figure.first_two.2.2.2.2.1⟩

end Axial
end Detector.Periods

#print axioms Detector.Periods.Axial.total_phase
#print axioms Detector.Periods.Axial.gavassino
#print axioms Detector.Periods.Axial.period_test
#print axioms Detector.Periods.Axial.figure_incompatible
#print axioms Detector.Periods.Axial.half_turn_model
#print axioms Detector.Periods.Axial.missing_separation
