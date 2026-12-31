import PeriodGenerator
import AffineEvolutionDomain
/-! Converse via uniqueness of the strong generator. Equality of the
Hamiltonians here is an equality of graphs on a complete Hilbert space. -/
open Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Periods
open Detector.Orbit Detector.Orbit.Seam Detector.Generator

namespace Axial
open Detector.Spectral Detector.General
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D B : H → H → Prop} {G V : ℝ → H ≃ₗᵢ[ℂ] H}

def shifted (V : ℝ → H ≃ₗᵢ[ℂ] H) (c k t : ℝ) : H ≃ₗᵢ[ℂ] H where
  toFun x := wave t c • V (k*t) x
  invFun x := (V (k*t)).symm (wave t (-c) • x)
  left_inv x := by
    dsimp only
    rw [smul_smul,mul_comm (wave t (-c)),Character.inverse,one_smul,LinearIsometryEquiv.symm_apply_apply]
  right_inv x := by
    dsimp only
    rw [LinearIsometryEquiv.apply_symm_apply,smul_smul,Character.inverse,one_smul]
  map_add' x y := by rw [map_add,smul_add]
  map_smul' a x := by rw [map_smul,smul_comm]; rfl
  norm_map' x := by
    change ‖wave t c • V (k*t) x‖ = ‖x‖
    rw [norm_smul,wave_unit,one_mul,LinearIsometryEquiv.norm_map]

def derivativeGraph (G : ℝ → H ≃ₗᵢ[ℂ] H) (x y : H) : Prop :=
  HasDerivAt (fun t => G t x) ((-Complex.I) • y) 0

theorem shifted_group (v : Autonomous B V) (c k : ℝ) :
    Autonomous (derivativeGraph (shifted V c k)) (shifted V c k) := by
  have h (t : ℝ) (x : H) : shifted V c k t x = wave t c • V (k*t) x := rfl
  refine ⟨?_,?_,?_,fun _ _ => Iff.rfl⟩
  · intro x; simp [h,wave,v.zero]
  · intro s t x
    rw [h,h,h,mul_add,v.add,map_smul,smul_smul,wave_product]
  · intro x
    have hw : Continuous (fun t => wave t c) :=
      continuous_iff_continuousAt.mpr (fun t => (wave_deriv c t).continuousAt)
    exact hw.smul ((v.strong x).comp ((continuous_const (y := k)).mul continuous_id))

theorem equivalence [CompleteSpace H] {J : H → H → Prop} (u : Autonomous D G)
    (v : Autonomous (fun x y => J x (-y)) V) {k : ℝ} (hk : k ≠ 0) (c : ℝ) :
    (∀ t x, G t x = wave t c • V (k*t) x) ↔
    (∀ x y, J x y ↔ D x ((c:ℂ) • x - (k:ℂ) • y)) := by
  refine ⟨angular u v hk,fun hj => ?_⟩
  have hs := shifted_group v c k
  have hg := angular hs v hk (c := c) (fun _ _ => rfl)
  have he : D = derivativeGraph (shifted V c k) := by
    funext x z
    apply propext
    let y := (k:ℂ)⁻¹ • ((c:ℂ) • x - z)
    have eq : (c:ℂ) • x - (k:ℂ) • y = z := by
      dsimp only [y]
      rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast hk : (k:ℂ) ≠ 0),
          one_smul,sub_sub_cancel]
    have iff := (hj x y).symm.trans (hg x y)
    rwa [eq] at iff
  rw [he] at u
  rw [Affine.unique_group u hs]
  exact fun _ _ => rfl

end Axial
end Detector.Periods

#print axioms Detector.Periods.Axial.shifted_group
#print axioms Detector.Periods.Axial.equivalence
