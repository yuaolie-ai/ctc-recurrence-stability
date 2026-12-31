import PeriodRepresentation
import PaperOneSpectral
/-! Three periods, the fixed seam and the spectral criterion. -/
open Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Periods
open Detector.Orbit Detector.Orbit.Seam Detector.Generator

namespace Bridge
open Symmetry Detector.Spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D B : H → H → Prop} {G V : ℝ → H ≃ₗᵢ[ℂ] H}

theorem fixed_group (u : Autonomous D G) (S : H ≃ₗᵢ[ℂ] H) :
    (∀ s t x, S (G (s+t) x) = S (G s (S (G t x)))) ↔ ∀ x, S x = x := by
  constructor
  · intro h x
    have he := S.injective (h 0 0 x)
    simp only [zero_add,u.zero] at he
    exact he.symm
  · intro h s t x
    rw [h,h,h,u.add]

theorem frame_adjusted (G : ℝ → H ≃ₗᵢ[ℂ] H) (R : H ≃ₗᵢ[ℂ] H) (T : ℝ) :
    ∃ S : H ≃ₗᵢ[ℂ] H, ∀ x, S (G T x) = R x := by
  refine ⟨(G T).symm.trans R,fun x => ?_⟩
  rw [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply]

variable [CompleteSpace H]
theorem circle_spectrum (u : Autonomous D G) {P N : ℝ} (ht : 0<P*N) :
    Implements G P N ↔ ∃ θ, spec D ⊆ grid (P*N) θ :=
  (descent u P N).trans (scalar_iff_grid u ht)

theorem incl (u : Autonomous D G) (a : H) (ha : ‖a‖=1)
    {p : ℝ} (hp : IsLeast {t | 0<t ∧ Scalar (G t)} p) {t : ℝ} (ht : 0<t) :
    (∃ θ, spec D ⊆ grid t θ) ↔ ∃ n : ℕ, 0<n ∧ t=(n:ℝ)*p :=
  (scalar_iff_grid u ht).symm.trans (one_circuit u a ha hp ht)

theorem periods_and_spectrum {M E : Type*} [TopologicalSpace M] [T1Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Orbit.Flow M E)
    (g : M → MetricForm E) (hk : F.Killing g) (x : M)
    (ht : g x (F.speed x) (F.speed x) < 0) (hf : ∃ s, Geometry.cycle F s)
    (u : Autonomous D G) (a : H) (ha : ‖a‖=1)
    {p : ℝ} (hp : IsLeast {t | 0<t ∧ Scalar (G t)} p) :
    ∃ (L P T : ℝ) (m : ℕ), 0<m ∧ IsLeast (F.returns x) L ∧
      IsLeast {s | Geometry.cycle F s} P ∧ P = (m:ℝ)*L ∧
      T = (∫ s in (0:ℝ)..L, F.lapse g (F.act s x)) ∧
      IsLeast {s | 0<s ∧ F.act (s/F.lapse g x) x = x} T ∧
      P*F.lapse g x = (m:ℝ)*T ∧
      (Scalar (G T) ↔ ∃ n : ℕ, 0<n ∧ T=(n:ℝ)*p) ∧
      (Scalar (G T) ↔ ∃ θ, spec D ⊆ grid T θ) ∧
      (Implements G P (F.lapse g x) ↔ ∃ θ, spec D ⊆ grid ((m:ℝ)*T) θ) ∧
      (Implements G P (F.lapse g x) →
        ∃ n : ℕ, 0<n ∧ (m:ℝ)*T=(n:ℝ)*p ∧ (Scalar (G T) ↔ m ∣ n)) := by
  obtain ⟨L,P,T,m,hm,hl,hp',_,_,he,hi,hT,hmin,hpT⟩ := Geometry.periods F g hk x ht hf
  have hpos := hmin.1.1
  have hpos' : 0<P*F.lapse g x := by
    rw [hpT]
    exact mul_pos (by exact_mod_cast hm) hpos
  refine ⟨L,P,T,m,hm,hl,hp',he,hi,hmin,hpT,one_circuit u a ha hp hpos,
    scalar_iff_grid u hpos,?_,?_⟩
  · simpa only [hpT] using circle_spectrum u hpos'
  · rw [hT] at hpos ⊢
    exact orbits u a ha hp hpos hm he

end Bridge
end Detector.Periods

#print axioms Detector.Periods.Bridge.fixed_group
#print axioms Detector.Periods.Bridge.frame_adjusted
#print axioms Detector.Periods.Bridge.circle_spectrum
#print axioms Detector.Periods.Bridge.incl
#print axioms Detector.Periods.Bridge.periods_and_spectrum
