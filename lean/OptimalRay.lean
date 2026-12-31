import CostAttainFock
import FixedGap

/-! For a pure target, a single nonnegative eigenvalue with a nonorthogonal
eigenvector controls every signed deficit. Conversely, saturation of a unit
test forces the eigenvector equation. No spectral decomposition is needed. -/
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
namespace Detector.Marginal
open Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ψ v : H} {D : H →L[ℂ] H} {d : ℝ}

theorem ray_value (hψ : ‖ψ‖ = 1) (hv : ‖v‖ = 1) (hD : NormalState D)
    (hd : 0 ≤ d) (hn : ⟪ψ,v⟫ ≠ 0)
    (he : rankOne ψ v - D v = (d:ℂ) • v) : distance ψ D = d := by
  let C := (d:ℂ) • (1 : H →L[ℂ] H) - (rankOne ψ - D)
  have hz : C v = 0 := by
    change (d:ℂ) • v - (rankOne ψ v - D v) = 0
    rw [he,sub_self]
  have hs (x y : H) : ⟪C x,y⟫ = ⟪x,C y⟫ := by
    simp only [C,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply,inner_sub_left,inner_sub_right,inner_smul_left,
      inner_smul_right,Complex.conj_ofReal,hD.1,(normal_pure hψ).1]
  have eq (x : H) :
      (⟪x,C x⟫).re = d * ‖x‖^2 - (‖⟪ψ,x⟫‖^2 - (⟪x,D x⟫).re) := by
    change (⟪x,(d:ℂ) • x - (rankOne ψ x - D x)⟫).re = _
    rw [inner_sub_right,inner_smul_right,inner_sub_right,Complex.sub_re,Complex.sub_re,
      Complex.re_ofReal_mul,pure_test]
    rw [show (⟪x,x⟫).re = ‖x‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _]
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℂ H
  have hp := ((density_iff b).mpr hD).2.1
  have hpos (x : H) : 0 ≤ (⟪x,C x⟫).re := by
    let a := ⟪ψ,x⟫ / ⟪ψ,v⟫
    let w := x - a • v
    have ho : ⟪ψ,w⟫ = 0 := by
      rw [show w = x - a • v from rfl,inner_sub_right,inner_smul_right,show a * ⟪ψ,v⟫ = _ from div_mul_cancel₀ _ hn,
        sub_self]
    have hw : ⟪w,C w⟫ = ⟪x,C x⟫ := by
      simp only [w,map_sub,map_smul,hz,smul_zero,sub_zero,inner_sub_left,
        inner_smul_left,← hs v x,mul_zero,inner_zero_left]
    rw [← hw,eq,ho,norm_zero]
    linarith [hp w,mul_nonneg hd (sq_nonneg ‖w‖)]
  apply le_antisymm
  · apply distance_of_deficits hψ hD
    intro x hx
    have hi := hpos x
    rw [eq] at hi
    have hv' : ‖x‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg x) hx 2
    exact (sub_nonneg.mp hi).trans (mul_le_of_le_one_right hd hv')
  · have hh := eq v
    rw [hz,inner_zero_right,Complex.zero_re,hv] at hh
    linarith [(le_abs_self _).trans (test_le ψ D v hv.le)]

omit [CompleteSpace H] in
private theorem saturated {y : H} (hv : ‖v‖ = 1) (hb : ‖y‖ ≤ d)
    (he : (⟪v,y⟫).re = d) : y = (d:ℂ) • v := by
  have hd := (norm_nonneg y).trans hb
  apply Eq.symm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_sq_le_sq _ le_rfl
  rw [norm_sub_sq (𝕜 := ℂ),norm_smul,hv,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hd,inner_smul_left,Complex.conj_ofReal,RCLike.re_to_complex,
    Complex.re_ofReal_mul,he]
  linarith [pow_le_pow_left₀ (norm_nonneg y) hb 2]

omit [CompleteSpace H] in
theorem ray_rigid (hψ : ‖ψ‖ = 1) (hv : ‖v‖ = 1) (hD : NormalState D)
    (hb : distance ψ D ≤ d) (he : ‖⟪ψ,v⟫‖^2 - (⟪v,D v⟫).re = d) :
    rankOne ψ v - D v = (d:ℂ) • v := by
  apply saturated hv
  · have h := (rankOne ψ - D).le_opNorm v
    rw [hv,mul_one] at h
    exact h.trans ((pure_op_le_distance hψ hD).trans hb)
  · rwa [inner_sub_right,Complex.sub_re,pure_test]

theorem one_pure (hv : ‖v‖ = 1) (hD : NormalState D)
    (he : (⟪v,D v⟫).re = 1) : D = rankOne v := by
  have hd : D v = v := by
    simpa using saturated hv ((normal_contract hD v).trans hv.le) he
  have hs : ⟪v,v⟫ = 1 := by rw [inner_self_eq_norm_sq_to_K,hv]; simp
  have hh : distance v D = 0 := by
    apply ray_value hv hv hD le_rfl (by rw [hs]; exact one_ne_zero)
    change ⟪v,v⟫ • v - D v = _
    rw [hs,hd,one_smul,sub_self,Complex.ofReal_zero,zero_smul]
  have hb := pure_op_le_distance hv hD
  rw [hh] at hb
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))).symm

#print axioms ray_value
#print axioms ray_rigid
#print axioms one_pure
end Detector.Marginal
