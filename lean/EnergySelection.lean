import AffineAverage

/-! Resonant selection from the autonomous generator, with the physics
convention that the second slot is linear. Only the tested vectors
need be energy eigenvectors. -/
open MeasureTheory
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000
namespace Detector.General.Affine
open Detector.Generator
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : H → H → Prop} {U : ℝ → H ≃ₗᵢ[ℂ] H} {x y : H} {a b : ℝ}
  (hU : Autonomous K U) (V : H →L[ℂ] H) (hx : K x ((a:ℂ) • x)) (hy : K y ((b:ℂ) • y))

def matrixElement (U : ℝ → H ≃ₗᵢ[ℂ] H) (V : H →L[ℂ] H) (x y : H) (t : ℝ) :=
  ⟪U t y,V (U t x)⟫

include hU hx hy
omit [CompleteSpace H] in
theorem energy_deriv (t : ℝ) :
    HasDerivAt (matrixElement U V x y)
      (Complex.I * ((b:ℂ)-(a:ℂ)) * matrixElement U V x y t) t := by
  have h₁ := (hU.domain hy t).2
  have h₂ := (V.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hU.domain hx t).2
  change HasDerivAt (fun s => V (U s x)) (V (-Complex.I • U t ((a:ℂ) • x))) t at h₂
  convert h₁.inner ℂ h₂ using 1
  simp only [matrixElement,ContinuousLinearMap.coe_restrictScalars,Function.comp_apply,
    map_smul,inner_smul_left,inner_smul_right,map_neg,Complex.conj_I,Complex.conj_ofReal]
  ring

theorem energy_selection (T : ℝ) (hz : ∃ z : ℂ, ∀ v, U T v = z • v) :
    ⟪y,average U T hU.strong V x⟫ =
      if b = a then (T:ℂ)*⟪y,V x⟫ else 0 := by
  let f := matrixElement U V x y
  let ω := Complex.I * ((b:ℂ)-(a:ℂ))
  have hd (t : ℝ) : HasDerivAt f (ω * f t) t := energy_deriv hU V hx hy t
  have h0 : f 0 = ⟪y,V x⟫ := by simp only [f,matrixElement,hU.zero]
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have h := (innerSL ℂ y).intervalIntegral_comp_comm
    ((rotating_strong U hU.strong V x).intervalIntegrable (μ := volume) 0 T)
  change (∫ t in (0:ℝ)..T, ⟪y,rotating U V t x⟫) =
    ⟪y,(∫ t in (0:ℝ)..T, rotating U V t x)⟫ at h
  have he (t : ℝ) : ⟪y,rotating U V t x⟫ = f t := by
    rw [rotating_apply,← (U t).inner_map_eq_flip]
    rfl
  simp_rw [he] at h
  rw [average_apply,← h]
  split_ifs with hab
  · have hzero (t : ℝ) : HasDerivAt f 0 t := by simpa [ω,hab] using hd t
    have hc (t : ℝ) : f t = f 0 := is_const_of_deriv_eq_zero
      (fun s => (hd s).differentiableAt) (fun s => (hzero s).deriv) t 0
    rw [show f = (fun _ => ⟪y,V x⟫) from funext (fun t => (hc t).trans h0),
      intervalIntegral.integral_const,sub_zero,← Complex.coe_smul,smul_eq_mul]
  · obtain ⟨z,hz⟩ := hz
    have hT : f T = f 0 := by
      rw [h0,← (U T).inner_map_map]
      simp only [f,matrixElement,hz,map_smul]
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((continuous_const.mul hf).intervalIntegrable 0 T)
    rw [hT,sub_self,intervalIntegral.integral_const_mul] at hi
    exact (mul_eq_zero.mp hi).resolve_left (mul_ne_zero Complex.I_ne_zero
      (sub_ne_zero.mpr (fun hh => hab (Complex.ofReal_injective hh))))

#print axioms energy_deriv
#print axioms energy_selection
end Detector.General.Affine
