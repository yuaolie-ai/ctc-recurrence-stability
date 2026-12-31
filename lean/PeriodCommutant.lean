import PeriodSynthesis
import LatBorelIntegral
/-! Alternative formulation of the argument at the end of Appendix B
of L. Gavassino, arXiv:2405.18640. The scalar-unitary commutant is an
explicit sector hypothesis. It also follows from our separating tests. -/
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

variable {ι : Type*} {O : ι → ℝ → H →L[ℂ] H} {k : ℝ}

def Sector (O : ι → ℝ → H →L[ℂ] H) : Prop :=
  ∀ R : H ≃ₗᵢ[ℂ] H, (∀ i x, O i 0 (R x) = R (O i 0 x)) → Scalar R

theorem separated_sector (a : H) (ha : ‖a‖=1) (sep : Separates O) :
    Sector O := by
  intro R h
  have he : Calibrated R (LinearIsometryEquiv.refl ℂ H) := by
    intro x y hx hy
    apply sep (R x) x (by rw [LinearIsometryEquiv.norm_map,hx]) hx _ y hy
    intro i
    rw [h,R.inner_map_map]
  obtain ⟨z,_,hz⟩ := (up_to_phase _ _ a ha).mp he
  exact ⟨z,hz⟩

theorem commutes_at_turn (hc : Covariant O V) (hp : ∀ i, O i (2*π) = O i 0)
    (i : ι) (x : H) : O i 0 (V (2*π) x) = V (2*π) (O i 0 x) := by
  have h := hc i 0 (2*π) x
  rw [zero_add,hp] at h
  rw [← h,LinearIsometryEquiv.apply_symm_apply]

theorem sector_turn (sec : Sector O) (hc : Covariant O V) (hp : ∀ i, O i (2*π) = O i 0) :
    Scalar (V (2*π)) := sec _ (commutes_at_turn hc hp)

def transform (R : H ≃ₗᵢ[ℂ] H) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  R.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp R.toContinuousLinearEquiv.toContinuousLinearMap)

theorem unit_ext {A B : H →L[ℂ] H} (h : ∀ x, ‖x‖=1 → ⟪x,A x⟫ = ⟪x,B x⟫) :
    A = B := by
  apply diagonal_ext
  intro x
  by_cases hx : x=0
  · simp [hx]
  have hn := norm_ne_zero_iff.mpr hx
  let y := ‖x‖⁻¹ • x
  have ht : ‖y‖ = 1 := by
    rw [show y = ‖x‖⁻¹ • x by rfl,norm_smul,Real.norm_eq_abs,abs_inv,
        abs_of_nonneg (norm_nonneg x),inv_mul_cancel₀ hn]
  have he : (‖x‖:ℂ) • y = x := by
    rw [Complex.coe_smul];exact smul_inv_smul₀ hn x
  conv_lhs => rw [← he]
  conv_rhs => rw [← he]
  simp only [map_smul A (‖x‖:ℂ) y,map_smul B (‖x‖:ℂ) y,inner_smul_left,inner_smul_right,h y ht]

theorem heisenberg (ho : Observed O G k) (i : ι) (t : ℝ) :
    transform (G t) (O i 0) = O i (k*t) := by
  apply unit_ext
  intro x hx
  change ⟪x,(G t).symm (O i 0 (G t x))⟫ = _
  rw [← (G t).inner_map_map x ((G t).symm _),LinearIsometryEquiv.apply_symm_apply,ho t i x hx]

theorem sector_calibrated (a : H) (ha : ‖a‖=1) (sec : Sector O) (hc : Covariant O V)
    (ho : Observed O G k) (t : ℝ) : Calibrated (G t) (V (k*t)) := by
  let R := (V (k*t)).symm.trans (G t)
  have hr : Scalar R := by
    apply sec
    intro i y
    obtain ⟨x,rfl⟩ := (V (k*t)).surjective y
    have he : (G t).symm (O i 0 (G t x)) = O i (k*t) x :=
      DFunLike.congr_fun (heisenberg ho i t) x
    have hv := hc i 0 (k*t) x
    rw [zero_add] at hv
    change O i 0 (G t ((V (k*t)).symm (V (k*t) x))) =
      G t ((V (k*t)).symm (O i 0 (V (k*t) x)))
    rw [LinearIsometryEquiv.symm_apply_apply,hv,← he,LinearIsometryEquiv.apply_symm_apply]
  obtain ⟨z,hz⟩ := hr
  refine (up_to_phase _ _ a ha).mpr ⟨z,phase_modulus R a ha z (hz a),fun x => ?_⟩
  have hx := hz (V (k*t) x)
  simpa only [R,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply] using hx

theorem sector_gavassino [CompleteSpace H] {J : H → H → Prop} {T : ℝ} (ht : 0<T)
    (u : Autonomous D G) (v : Autonomous (fun x y => J x (-y)) V)
    (a : H) (ha : ‖a‖=1) (sec : Sector O) (hc : Covariant O V)
    (single : ∀ i, O i (2*π) = O i 0) (readout : Observed O G (2*π/T)) :
    ∃ c β : ℝ, (∀ t x, G t x = wave t c • V ((2*π/T)*t) x) ∧
      (∀ x y, J x y ↔ D x ((c:ℂ) • x - ((2*π/T:ℝ):ℂ) • y)) ∧
      (∀ x, G T x = Complex.exp (-((T*c-β:ℝ):ℂ)*Complex.I) • x) ∧
      Scalar (G T) ∧ spec D ⊆ grid T (T*c-β) := by
  obtain ⟨c,hh⟩ := lift u v a ha (sector_calibrated a ha sec hc readout)
  obtain ⟨β,hb⟩ := (scalar_phase a ha _).mp (sector_turn sec hc single)
  have hfin := total_phase ht hh hb
  exact ⟨c,β,hh,angular u v (by positivity) hh,hfin,⟨_,hfin⟩,(paper_lattice u ht _).mp hfin⟩

end Axial
end Detector.Periods

#print axioms Detector.Periods.Axial.separated_sector
#print axioms Detector.Periods.Axial.commutes_at_turn
#print axioms Detector.Periods.Axial.sector_turn
#print axioms Detector.Periods.Axial.unit_ext
#print axioms Detector.Periods.Axial.heisenberg
#print axioms Detector.Periods.Axial.sector_calibrated
#print axioms Detector.Periods.Axial.sector_gavassino
