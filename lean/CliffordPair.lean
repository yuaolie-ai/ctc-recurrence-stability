import AutonomousOrbit
import PhaseTolerance

/-! Spectral test on a fixed input for the two anticommuting involutions
in the two-qubit example. Only algebraic Clifford relations are required. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000
namespace Detector.Clifford
open Detector.Generator Detector.Instability Detector.Resonant Detector.Tolerance Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {K : H → H → Prop} {U : ℝ → H ≃ₗᵢ[ℂ] H}
  {A B : H →L[ℂ] H} {x : H} {a b r T : ℝ}

theorem eigen_time (hU : Autonomous K U) {E : ℝ} (hx : K x (E • x)) (t : ℝ) :
    U t x = Complex.exp (((-(t*E):ℝ):ℂ) * Complex.I) • x := by
  have hd (s : ℝ) : HasDerivAt (fun s => centerOrbit E U s x) 0 s := by
    simpa only [map_zero,smul_zero] using
      centerOrbit_deriv (y := (0:H)) hU (by simpa using hx : K x (E • x + 0)) s
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simp only [centerOrbit_apply,hU.zero,zero_mul,Complex.ofReal_zero,Complex.exp_zero,one_smul] at he
  rw [Complex.ofReal_neg,neg_mul,Complex.exp_neg]
  conv_rhs => rw [← he,inv_smul_smul₀ (Complex.exp_ne_zero _)]

def mixOp (A B : H →L[ℂ] H) (a b : ℝ) : H →L[ℂ] H :=
  (a:ℂ) • A + (b:ℂ) • B

structure Pair (A B : H →L[ℂ] H) : Prop where
  left : ∀ x, A (A x) = x
  right : ∀ x, B (B x) = x
  anti : ∀ x, A (B x) = -B (A x)
  sa : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫
  sb : ∀ x y, ⟪B x,y⟫ = ⟪x,B y⟫

theorem square (h : Pair A B) (hr : r^2 = a^2+b^2) (x : H) :
    mixOp A B a b (mixOp A B a b x) = (r:ℂ)^2 • x := by
  have h' : (r:ℂ)^2 = (a:ℂ)^2+(b:ℂ)^2 := by exact_mod_cast hr
  simp only [mixOp,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,map_add,map_smul,
    h.left,h.right,h.anti,h']
  module

theorem swap (h : Pair A B) (hr : r^2 = a^2+b^2) (hp : 0 < r)
    (hx : ‖x‖ = 1) (ha : ⟪x,A x⟫ = 0) (hb : ⟪x,B x⟫ = 0) :
    ∃ y, ‖y‖ = 1 ∧ ⟪x,y⟫ = 0 ∧ mixOp A B a b x = (r:ℂ) • y ∧
      mixOp A B a b y = (r:ℂ) • x := by
  let Q := mixOp A B a b
  let y := (r:ℂ)⁻¹ • Q x
  have nz : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have h1 : Q x = (r:ℂ) • y := (smul_inv_smul₀ nz (Q x)).symm
  have h2 : Q y = (r:ℂ) • x := by
    unfold y
    rw [map_smul]
    unfold Q
    rw [square h hr,sq,mul_smul,inv_smul_smul₀ nz]
  refine ⟨y,?_,?_,h1,h2⟩
  · have hs : ⟪Q x,y⟫ = ⟪x,Q y⟫ := by
      simp only [Q,mixOp,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
        inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal,h.sa,h.sb]
    rw [h1,h2] at hs
    change ⟪(r:ℂ) • y,y⟫ = ⟪x,(r:ℂ) • x⟫ at hs
    simp only [inner_smul_left,inner_smul_right,Complex.conj_ofReal] at hs
    have hy := mul_left_cancel₀ nz hs
    have hyy : ‖y‖^2 = ‖x‖^2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hy]
    rw [hx] at hyy
    nlinarith [norm_nonneg y]
  · simp only [y,Q,mixOp,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      inner_add_right,inner_smul_right,ha,hb,mul_zero,add_zero]

theorem sectors (h : Pair A B) (hr : r^2 = a^2+b^2) (hp : 0 < r)
    (hx : ‖x‖ = 1) (ha : ⟪x,A x⟫ = 0) (hb : ⟪x,B x⟫ = 0) :
    ∃ u v, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u,v⟫ = 0 ∧ x = plus u v ∧
      mixOp A B a b u = (r:ℂ) • u ∧ mixOp A B a b v = -(r:ℂ) • v := by
  obtain ⟨y,hy,ho,h1,h2⟩ := swap h hr hp hx ha hb
  obtain ⟨h₁,h₂,h₃⟩ := orthonormal_pair hx hy ho
  refine ⟨_,_,h₁,h₂,h₃,?_,?_,?_⟩
  · rw [plus,aligned_sum,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne')]
  · rw [plus,map_smul,map_add,h1,h2,add_comm,← smul_add,smul_comm]
  · rw [minus,map_smul,map_sub,h1,h2]
    module

#print axioms eigen_time
#print axioms square
#print axioms swap
#print axioms sectors
end Detector.Clifford
