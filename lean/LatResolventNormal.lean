import LatGraphSpectrum
import Mathlib.Algebra.Algebra.Spectrum.Basic

/-! The bounded resolvent R = (1+iK)⁻¹ is normal and injective.
An inverse as a bounded operator need not exist for R itself. -/
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
namespace Detector.Spectral
open Detector.Generator Detector.Stone
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {K : H → H → Prop}

theorem reg_eq (P : Reg K 1) (x : H) : P.R x + Complex.I • P.B x = x := by
  simpa only [Complex.ofReal_one,one_mul] using P.eqn x

theorem reg_injective (hu : ∀ y, K 0 y → y = 0) (P : Reg K 1) :
    Function.Injective P.R := by
  intro x y he
  have hh := P.graph (x-y)
  rw [map_sub,he,sub_self] at hh
  have h := reg_eq P (x-y)
  rw [hu _ hh,map_sub,he,sub_self,smul_zero,add_zero] at h
  exact sub_eq_zero.mp h.symm

theorem reg_solve (hk : AdjGraph K) (P : Reg K 1) {x y : H} (h : K x y) :
    P.R (x + Complex.I • y) = x := by
  apply res_first_unique hk (P.graph _) h 1
  rw [P.eqn,Complex.ofReal_one,one_mul]

variable [CompleteSpace H]

theorem reg_normal (hk : AdjGraph K) (hu : ∀ y, K 0 y → y = 0) (P : Reg K 1) :
    IsStarNormal P.R := by
  obtain ⟨R,B,hg,he,hc⟩ := resolvent hk hu (-1) (by norm_num)
  let Q : Reg K (-1) := ⟨R,B,hg,he,hc⟩
  have hs : star P.R = Q.R := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right,Reg.dual_R hk P Q]
  have hp (x : H) : P.R x = x - Complex.I • P.B x := eq_sub_iff_add_eq.mpr (reg_eq P x)
  have hq (x : H) : Q.R x = x + Complex.I • Q.B x := by
    have hh := Q.eqn x
    rw [Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul,neg_smul,← sub_eq_add_neg] at hh
    exact sub_eq_iff_eq_add.mp hh
  have hc' (x : H) : P.B (Q.B x) = Q.B (P.B x) :=
    Reg.commute hk P Q Q (by rw [neg_neg]; exact P) x
  constructor
  change star P.R * P.R = P.R * star P.R
  rw [hs]
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hq,hp,hq,hp,
    map_add,map_sub,map_smul,map_smul,hc']
  module

#print axioms reg_eq
#print axioms reg_injective
#print axioms reg_solve
#print axioms reg_normal
end Detector.Spectral
