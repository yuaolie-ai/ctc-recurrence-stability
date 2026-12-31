import FockSource
/-! The negative sign of the energy shift and a variational check on the full domain. -/

open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
namespace Detector.Boson.Weyl
open Detector.Boson Detector.Shell

variable {T : ℝ} (hT : 0 < T) (g : Coeff Labels) (α : ℝ)

def dressed (a : Occ Labels) := (displacement (k hT g) α).symm (ket a)

theorem dressed_unit (a : Occ Labels) : ‖dressed hT g α a‖ = 1 := by
  rw [dressed,LinearIsometryEquiv.norm_map,ket_norm]

theorem dressed_energy (a : Occ Labels) :
    source T g α (dressed hT g α a)
      (((2*Real.pi*(energy a:ℝ)/T - α^2*S T g:ℝ):ℂ) • dressed hT g α a) := by
  apply (complete_square hT g α _ _).mpr
  rw [← add_smul,← Complex.ofReal_add,sub_add_cancel,map_smul,dressed,
    LinearIsometryEquiv.apply_symm_apply]
  exact K_ket T a

include hT in
theorem K_nonneg {x y : F} (h : K T x y) : 0 ≤ ⟪x,y⟫.re := by
  have hv := Complex.reCLM.hasSum (lp.hasSum_inner (𝕜 := ℂ) x y)
  change 0 ≤ Complex.reCLM ⟪x,y⟫
  rw [← hv.tsum_eq]
  apply tsum_nonneg
  intro a
  change 0 ≤ ⟪x a,y a⟫.re
  rw [RCLike.inner_apply,h a,mul_assoc,Complex.mul_conj,
    ← Complex.ofReal_mul,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  positivity

include hT in
theorem lower_bound {x y : F} (h : source T g α x y) :
    -(α^2*S T g)*‖x‖^2 ≤ ⟪x,y⟫.re := by
  have hv := K_nonneg hT ((complete_square hT g α x y).mp h)
  rw [LinearIsometryEquiv.inner_map_map,inner_add_right,inner_smul_right,
    inner_self_eq_norm_sq_to_K] at hv
  change 0 ≤ (⟪x,y⟫ + ((α^2*S T g:ℝ):ℂ) * (‖x‖:ℂ)^2).re at hv
  rw [Complex.add_re,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re] at hv
  linarith

include hT in
theorem ground_energy : IsLeast
    {r : ℝ | ∃ x y : F, ‖x‖ = 1 ∧ source T g α x y ∧ r = ⟪x,y⟫.re}
    (-(α^2*S T g)) := by
  constructor
  · refine ⟨_,_,dressed_unit hT g α 0,dressed_energy hT g α 0,?_⟩
    rw [inner_smul_right,inner_self_eq_norm_sq_to_K,dressed_unit]
    simp [energy,← Complex.ofReal_pow]
  · rintro _ ⟨x,y,hx,h,rfl⟩
    simpa only [hx,one_pow,mul_one] using lower_bound hT g α h

#print axioms dressed_unit
#print axioms dressed_energy
#print axioms K_nonneg
#print axioms lower_bound
#print axioms ground_energy
end Detector.Boson.Weyl
