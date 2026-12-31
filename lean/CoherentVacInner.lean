import CoherentVac

/-! Vacuum Gaussian and coherent overlaps, with the inner product linear
in its second argument. The rescaled coherent family realizes the
exponential kernel in the same occupation-number Fock space. -/
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
namespace Detector.Boson.Weyl
open Detector.Boson Detector.Shell
set_option maxHeartbeats 1500000
variable (f : Coeff Labels)

theorem charVac_closed (t : ℝ) :
    charVac f t = Complex.exp (-((t:ℂ)^2 * (‖f‖:ℂ)^2 / 2)) := by
  let A := fun r : ℝ => (r:ℂ)^2 * (‖f‖:ℂ)^2 / 2
  have hA (s : ℝ) : HasDerivAt A ((s:ℂ)*(‖f‖:ℂ)^2) s := by
    have h := ((((hasDerivAt_id' s).pow 2).ofReal_comp).mul_const ((‖f‖:ℂ)^2)).div_const 2
    unfold A
    push_cast at h
    convert h using 1
    ring
  have hd (s : ℝ) : HasDerivAt (fun r => Complex.exp (A r) * charVac f r) 0 s := by
    convert (hA s).cexp.mul (charVac_deriv f s) using 1
    ring
  have h := is_const_of_deriv_eq_zero
    (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) t 0
  have he : Complex.exp (A t) * charVac f t = 1 := by
    simpa only [show A 0 = 0 by simp [A],Complex.exp_zero,charVac_zero,mul_one] using h
  change charVac f t = Complex.exp (-A t)
  rw [Complex.exp_neg,← one_mul (Complex.exp (A t))⁻¹,← he,mul_comm _ (_:ℂ)⁻¹,
    ← mul_assoc,inv_mul_cancel₀ (Complex.exp_ne_zero _),one_mul]

theorem vacuum_expectation :
    ⟪ket 0,D f (ket 0)⟫ = Complex.exp (-(‖f‖:ℂ)^2/2) := by
  simpa only [Complex.ofReal_one,one_pow,one_mul,neg_div] using charVac_closed f 1

#print axioms charVac_closed
#print axioms vacuum_expectation

variable (g : Coeff Labels)

def coherent (f : Coeff Labels) : F := D f (ket 0)

theorem coherent_inner_phase :
    ⟪coherent f,coherent g⟫ =
      Complex.exp (((⟪f,g⟫.im:ℝ):ℂ) * Complex.I - (‖f-g‖:ℂ)^2 / 2) := by
  have h : ⟪D f (ket 0),D g (ket 0)⟫ = ⟪ket 0,D (-f) (D g (ket 0))⟫ := by
    rw [D_neg,← (D f).inner_map_map (ket 0) ((D f).symm _),
      LinearIsometryEquiv.apply_symm_apply]
  rw [coherent,coherent,h,D_projective,inner_smul_right,vacuum_expectation,
    inner_neg_left,Complex.neg_im,Complex.ofReal_neg,neg_neg,neg_add_eq_sub,
    norm_sub_rev g f,← Complex.exp_add,neg_div]
  simp only [sub_eq_add_neg]

theorem coherent_inner :
    ⟪coherent f,coherent g⟫ =
      Complex.exp (⟪f,g⟫ - (‖f‖:ℂ)^2 / 2 - (‖g‖:ℂ)^2 / 2) := by
  rw [coherent_inner_phase,← Complex.ofReal_pow,norm_sub_sq (𝕜 := ℂ),RCLike.re_to_complex]
  congr 1
  push_cast
  linear_combination Complex.re_add_im ⟪f,g⟫

theorem coherent_norm : ‖coherent f‖ = 1 := by
  rw [coherent,LinearIsometryEquiv.norm_map]
  have hv : ⟪(ket 0 : F),ket 0⟫ = 1 := by rw [ket_inner,ket_self]
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),hv]
  simp

def expVec (f : Coeff Labels) : F :=
  Complex.exp ((‖f‖:ℂ)^2 / 2) • coherent f

theorem expVec_inner : ⟪expVec f,expVec g⟫ = Complex.exp ⟪f,g⟫ := by
  rw [expVec,expVec,inner_smul_left,inner_smul_right,coherent_inner,
    ← Complex.exp_conj,map_div₀,map_pow,Complex.conj_ofReal,map_ofNat,
    ← Complex.exp_add,← Complex.exp_add]
  congr 1
  ring

#print axioms coherent_inner_phase
#print axioms coherent_inner
#print axioms coherent_norm
#print axioms expVec_inner

theorem expVec_zero : expVec 0 = ket 0 := by
  simp [expVec,coherent,D_zero]

theorem coherent_shift : D f (coherent g) =
    Complex.exp (-((⟪f,g⟫.im:ℝ):ℂ) * Complex.I) • coherent (f+g) :=
  D_projective f g (ket 0)

theorem expVec_shift : D f (expVec g) =
    Complex.exp (-(‖f‖:ℂ)^2 / 2 - ⟪f,g⟫) • expVec (f+g) := by
  rw [expVec,expVec,map_smul,coherent_shift,smul_smul,smul_smul,
    ← Complex.exp_add,← Complex.exp_add]
  congr 2
  rw [← Complex.ofReal_pow ‖f+g‖,norm_add_sq (𝕜 := ℂ),RCLike.re_to_complex]
  push_cast
  linear_combination -Complex.re_add_im ⟪f,g⟫

#print axioms expVec_zero
#print axioms coherent_shift
#print axioms expVec_shift
end Detector.Boson.Weyl
