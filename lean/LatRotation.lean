import PauliFlow
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Exact half-angle rotation of the two-qubit Hamiltonian.
The exponential uses the real Banach-algebra series on complex-linear
operators. The imaginary unit appears in the operator argument. -/
open Detector.Clifford NormedSpace
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Pauli
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

def skewAxis : Two →L[ℂ] Two := XX * ZI
def YX : Two →L[ℂ] Two := Complex.I • skewAxis

/-- The action of Y ⊗ X in the ordered basis 00, 01, 10, 11. -/
theorem yx_apply (x : Two) (j : Fin 4) :
    YX x j = ![-Complex.I*x 3,-Complex.I*x 2,Complex.I*x 1,Complex.I*x 0] j := by
  fin_cases j <;> simp [YX,skewAxis,ContinuousLinearMap.mul_apply,x_apply,z_apply,
    PiLp.smul_apply]

theorem skew_square : skewAxis * skewAxis = -1 := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [skewAxis,ContinuousLinearMap.mul_apply,pauli_pair.anti,map_neg,
    pauli_pair.left,pauli_pair.right,ContinuousLinearMap.neg_apply,ContinuousLinearMap.one_apply]

theorem skew_adjoint : star skewAxis = -skewAxis := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  simp only [skewAxis,ContinuousLinearMap.mul_apply,ContinuousLinearMap.neg_apply,
    inner_neg_left,← pauli_pair.sb,← pauli_pair.sa,pauli_pair.anti]

section
variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

def turn (Q : E) (t : ℝ) : E :=
  Real.cos t • (1 : E) + Real.sin t • Q

theorem turn_exp {Q : E} (hQ : Q * Q = -1) (t : ℝ) :
    exp ℝ (t • Q) = turn Q t := by
  have dr (s : ℝ) : HasDerivAt (turn Q) (turn Q s * Q) s := by
    have h := ((Real.hasDerivAt_cos s).smul_const (1 : E)).add
      ((Real.hasDerivAt_sin s).smul_const Q)
    unfold turn
    rw [add_mul,smul_mul_assoc,one_mul,smul_mul_assoc,hQ,
      smul_neg,add_comm,← neg_smul]
    exact h
  let g := fun s : ℝ => turn Q s * exp ℝ (s • (-Q))
  have dg (s : ℝ) : HasDerivAt g 0 s := by
    have h := (dr s).mul (hasDerivAt_exp_smul_const' (-Q) s)
    rw [neg_mul,mul_neg,mul_assoc,add_neg_cancel] at h
    exact h
  have h := is_const_of_deriv_eq_zero (fun s => (dg s).differentiableAt)
    (fun s => (dg s).deriv) t 0
  have hz : turn Q 0 = 1 := by simp [turn]
  change turn Q t * exp ℝ (t • (-Q)) = turn Q 0 * exp ℝ ((0:ℝ) • (-Q)) at h
  rw [hz,zero_smul,exp_zero,one_mul,smul_neg] at h
  have hk := congrArg (fun A : E => A * exp ℝ (t • Q)) h
  dsimp only at hk
  rw [mul_assoc,← exp_add_of_commute (𝕂 := ℝ) (Commute.refl (t • Q)).neg_left,
    neg_add_cancel,exp_zero,mul_one,one_mul] at hk
  exact hk.symm

theorem turn_inverse {Q : E} (hQ : Q * Q = -1) (t : ℝ) :
    turn Q (-t) * turn Q t = 1 ∧ turn Q t * turn Q (-t) = 1 := by
  rw [← turn_exp hQ,← turn_exp hQ,neg_smul,
    ← exp_add_of_commute (𝕂 := ℝ) (Commute.refl (t • Q)).neg_left,
    ← exp_add_of_commute (𝕂 := ℝ) (Commute.refl (t • Q)).neg_right,
    neg_add_cancel,add_neg_cancel,exp_zero]
  exact ⟨rfl,rfl⟩

omit [CompleteSpace E] in
theorem turn_conjugation {Q A B : E} (ha : Q * A = B) (hb : A * Q = -B)
    (hc : B * Q = A) (t : ℝ) :
    turn Q t * A * turn Q (-t) = Real.cos (t+t) • A + Real.sin (t+t) • B := by
  simp only [turn,Real.cos_neg,Real.sin_neg,Real.sin_add,Real.cos_add]
  rw [add_mul,smul_mul_assoc,one_mul,smul_mul_assoc,ha,mul_add,mul_smul_comm,
    mul_one,mul_smul_comm,add_mul,smul_mul_assoc,smul_mul_assoc,hb,hc]
  module
end

def spinRot := turn skewAxis

theorem yx_exp (t : ℝ) :
    exp ℝ ((-Complex.I*(t:ℂ)) • YX) = spinRot t := by
  rw [YX,smul_smul,mul_right_comm,neg_mul,Complex.I_mul_I,neg_neg,one_mul]
  refine Eq.trans (congrArg (exp ℝ) ?_) (turn_exp skew_square t)
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.smul_apply]
  exact Complex.coe_smul t _

theorem spinRot_star (t : ℝ) : star (spinRot t) = spinRot (-t) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  simp only [spinRot,turn,Real.cos_neg,Real.sin_neg,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,← Complex.coe_smul,
    inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Complex.ofReal_neg,map_neg,neg_mul]
  rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
    skew_adjoint,ContinuousLinearMap.neg_apply,inner_neg_left,mul_neg]

theorem spinRot_unitary (t : ℝ) : star (spinRot t) * spinRot t = 1 ∧
    spinRot t * star (spinRot t) = 1 := by
  rw [spinRot_star]
  exact turn_inverse skew_square t

theorem spinRot_conjugation (t : ℝ) :
    spinRot t * ZI * spinRot (-t) = mixOp ZI XX (Real.cos (t+t)) (Real.sin (t+t)) := by
  have ha : skewAxis * ZI = XX := by
    ext x
    simp only [skewAxis,ContinuousLinearMap.mul_apply,pauli_pair.left]
  have hb : ZI * skewAxis = -XX := by
    ext x
    simp only [skewAxis,ContinuousLinearMap.mul_apply,pauli_pair.anti,
      pauli_pair.left,ContinuousLinearMap.neg_apply]
  have hc : XX * skewAxis = ZI := by
    ext x
    simp only [skewAxis,ContinuousLinearMap.mul_apply,pauli_pair.right]
  refine (turn_conjugation ha hb hc t).trans ?_
  apply ContinuousLinearMap.ext
  intro x
  simp only [mixOp,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    Complex.coe_smul]

theorem yx_conjugation (u : ℝ) :
    exp ℝ ((-Complex.I*((u/2:ℝ):ℂ)) • YX) * ZI *
      exp ℝ ((Complex.I*((u/2:ℝ):ℂ)) • YX) = mixOp ZI XX (Real.cos u) (Real.sin u) := by
  rw [yx_exp,show Complex.I*((u/2:ℝ):ℂ) = -Complex.I*((-(u/2):ℝ):ℂ) by
    rw [Complex.ofReal_neg,neg_mul_neg],yx_exp,spinRot_conjugation,add_halves]

theorem ham_conjugation (T u : ℝ) :
    exp ℝ ((-Complex.I*((u/2:ℝ):ℂ)) • YX) * ham T 1 0 *
      exp ℝ ((Complex.I*((u/2:ℝ):ℂ)) • YX) =
        ham T (Real.cos u) (Real.sin u) := by
  have hz : mixOp ZI XX 1 0 = ZI := by
    apply ContinuousLinearMap.ext
    intro x
    simp [mixOp]
  rw [ham,ham,hz,← yx_conjugation]
  have he {E : Type} [NormedRing E] [NormedAlgebra ℝ E] (A B C : E) (r : ℝ) :
      A * (r • B) * C = r • (A * B * C) := by
    rw [mul_smul_comm,smul_mul_assoc]
  exact he (E := Two →L[ℂ] Two) (exp ℝ ((-Complex.I*((u/2:ℝ):ℂ)) • YX)) ZI
    (exp ℝ ((Complex.I*((u/2:ℝ):ℂ)) • YX)) (Real.pi/T)

#print axioms ham_conjugation
#print axioms yx_apply
#print axioms skew_square
#print axioms skew_adjoint
#print axioms turn_exp
#print axioms turn_inverse
#print axioms turn_conjugation
#print axioms yx_exp
#print axioms spinRot_star
#print axioms spinRot_unitary
#print axioms spinRot_conjugation
#print axioms yx_conjugation
end Detector.Pauli
