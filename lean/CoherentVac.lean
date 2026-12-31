import SegalExpProductLabels

/-! Vacuum characteristic function in the compact-time representation.
All unbounded generators are tested on the vacuum, using weak translation
and rotation to avoid presupposing a domain for a formal power series. -/
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
namespace Detector.Boson.Weyl
open Detector.Boson Detector.Shell
set_option maxHeartbeats 1500000
variable (f : Coeff Labels)

theorem vacuum_scale (a : ℂ) :
    segal (a • f) vacuum = a • segal f vacuum := by
  apply (segal_vac (a • f)).unique
  apply ((segal_vac f).const_smul a).congr_fun
  intro i
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_smul]

theorem vacuum_gen : gen (Complex.I • f) vacuum = segal f vacuum := by
  rw [gen,vacuum_scale,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]

theorem vacuum_graph : weakGraph f vacuum (segal f vacuum) :=
  (generator_iff f _ _).mp (generator_core f vac0)

theorem area_i : (area f (Complex.I • f) : ℂ) = 2 * (‖f‖:ℂ)^2 := by
  rw [area_as_bracket,inner_smul_left,inner_smul_right,Complex.conj_I,
    inner_self_eq_norm_sq_to_K]
  change -Complex.I * (Complex.I * (‖f‖:ℂ)^2 - -Complex.I * (‖f‖:ℂ)^2) = _
  linear_combination -2 * (‖f‖:ℂ)^2 * Complex.I_mul_I

def charVac (t : ℝ) : ℂ := ⟪vacuum,displacement (Complex.I • f) t vacuum⟫

theorem charVac_zero : charVac f 0 = 1 := by
  rw [charVac,disp_zero,vacuum,ket_inner,ket_self]

theorem vacuum_amplitude (t : ℝ) :
    ⟪vacuum,displacement (Complex.I • f) t (segal f vacuum)⟫ =
      -(t:ℂ) * (‖f‖:ℂ)^2 * charVac f t := by
  have h := weak_rotate (Complex.I • f) (vacuum_graph (Complex.I • f)) vac0 t
  rw [vacuum_scale,map_smul,inner_smul_right,inner_smul_left,Complex.conj_I,neg_mul,
    ← mul_neg] at h
  have he := mul_left_cancel₀ Complex.I_ne_zero h
  have hu := weak_translate f (Complex.I • f) (vacuum_graph f) vac0 t
  rw [area_i] at hu
  unfold charVac
  linear_combination he / 2 - hu / 2

theorem charVac_deriv (t : ℝ) :
    HasDerivAt (charVac f) (-(t:ℂ) * (‖f‖:ℂ)^2 * charVac f t) t := by
  have h := (hasDerivAt_const t (vacuum : F)).inner ℂ
    (core_deriv (Complex.I • f) vac0 t)
  simpa only [inner_zero_left,add_zero,vacuum_gen,vacuum_amplitude] using h

#print axioms vacuum_scale
#print axioms vacuum_gen
#print axioms vacuum_graph
#print axioms area_i
#print axioms charVac_zero
#print axioms vacuum_amplitude
#print axioms charVac_deriv
end Detector.Boson.Weyl
