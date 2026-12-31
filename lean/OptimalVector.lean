import OptimalSchedule
import PhaseRigid

open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 170000
namespace Detector.Marginal
open Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U V : H ≃ₗᵢ[ℂ] H} {ψ : H}

def onState (U : H ≃ₗᵢ[ℂ] H) (ψ : H) (J : Finset ℂ) (p : ℝ) :=
  ∑ i ∈ J, (share (atom U ψ) J p i:ℂ) • rankOne (axis U ψ i)

def witness (U : H ≃ₗᵢ[ℂ] H) (ψ : H) (J : Finset ℂ) (p : ℝ) :=
  clipped U ψ J (threshold (atom U ψ) J p)

def offVector (U : H ≃ₗᵢ[ℂ] H) (ψ : H) (J : Finset ℂ) (p : ℝ) :=
  (‖witness U ψ J p‖:ℂ)⁻¹ • witness U ψ J p

namespace Active
variable {J : Finset ℂ} {p : ℝ} (h : Active (atom U ψ) J p) (hp : 0 < p)
include h hp

theorem axis_unit (i : ℂ) (hi : i ∈ J) : ‖axis U ψ i‖ = 1 :=
  (axis_spec U ψ i).2.1 ((h.strict hp).trans ((h.test i).mp hi))

theorem on_branch : BranchState U (onState U ψ J p) :=
  phase_normal J _ _ (h.axis_unit hp) (fun i _ => (axis_spec U ψ i).1) h.weights h.total

theorem axis_inner (i : ℂ) (hi : i ∈ J) :
    ⟪axis U ψ i,witness U ψ J p⟫ = (threshold (atom U ψ) J p:ℂ) := by
  rw [witness,clipped_active U ψ J _ hi _ (axis_spec U ψ i).1,
    inner_self_eq_norm_sq_to_K,h.axis_unit hp i hi]
  simp

theorem witness_pair (hψ : ‖ψ‖ = 1) :
    ⟪ψ,witness U ψ J p⟫ = (level (atom U ψ) J p:ℂ) := by
  rw [witness,clipped_pair U ψ J _ hψ,h.balance hp]

theorem witness_pos (hψ : ‖ψ‖ = 1) : 0 < ‖witness U ψ J p‖ := by
  apply norm_pos_iff.mpr
  intro he
  have hh := h.witness_pair hp hψ
  rw [he,inner_zero_right] at hh
  exact (Complex.ofReal_ne_zero.mpr h.root.ne') hh.symm

theorem off_unit (hψ : ‖ψ‖ = 1) : ‖offVector U ψ J p‖ = 1 := by
  rw [offVector,norm_smul,norm_inv,Complex.norm_real,norm_norm,
    inv_mul_cancel₀ (h.witness_pos hp hψ).ne']

theorem off_pair (hψ : ‖ψ‖ = 1) : ⟪ψ,offVector U ψ J p⟫ ≠ 0 := by
  rw [offVector,inner_smul_right,h.witness_pair hp hψ]
  exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (h.witness_pos hp hψ).ne'))
    (Complex.ofReal_ne_zero.mpr h.root.ne')

theorem eigen_raw (hψ : ‖ψ‖ = 1) :
    let w := witness U ψ J p
    rankOne ψ w - (p:ℂ) • onState U ψ J p w =
      (level (atom U ψ) J p:ℂ) • w := by
  intro w
  have hg : rankOne ψ w = (level (atom U ψ) J p:ℂ) • ψ := by
    change ⟪ψ,witness U ψ J p⟫ • ψ = _
    rw [h.witness_pair hp hψ]
  rw [hg,onState,ContinuousLinearMap.sum_apply,Finset.smul_sum]
  unfold w witness clipped
  rw [smul_sub,Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [ContinuousLinearMap.smul_apply]
  change (p:ℂ) • (_ • (⟪axis U ψ i,witness U ψ J p⟫ • axis U ψ i)) = _
  rw [h.axis_inner hp i hi,smul_smul,smul_smul,smul_smul,← Complex.ofReal_mul,
      ← Complex.ofReal_mul,mul_assoc p,h.pay hp,Complex.ofReal_mul]

#print axioms axis_unit
#print axioms on_branch
#print axioms axis_inner
#print axioms witness_pair
#print axioms witness_pos
#print axioms off_unit
#print axioms off_pair
#print axioms eigen_raw
end Active
end Detector.Marginal
