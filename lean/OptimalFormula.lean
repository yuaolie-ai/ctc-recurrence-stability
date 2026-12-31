import OptimalVector
import OptimalCertificate
import InvariantCap

open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 170000
namespace Detector.Marginal
open Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U V : H ≃ₗᵢ[ℂ] H} {ψ : H}

namespace Active
variable {J : Finset ℂ} {p : ℝ} (h : Active (atom U ψ) J p) (hp : 0 < p)
include h hp


theorem residual_eigen (hψ : ‖ψ‖ = 1) :
    let v := offVector U ψ J p
    rankOne ψ v - mix p (rankOne v) (onState U ψ J p) v =
      ((level (atom U ψ) J p + p - 1:ℝ):ℂ) • v := by
  intro v
  have hv : rankOne v v = v := by
    change ⟪v,v⟫ • v = v
    rw [inner_self_eq_norm_sq_to_K,show ‖v‖ = 1 from h.off_unit hp hψ]
    simp
  have he : rankOne ψ v - (p:ℂ) • onState U ψ J p v =
      (level (atom U ψ) J p:ℂ) • v := by
    unfold v offVector
    rw [map_smul,map_smul,smul_comm (p:ℂ),← smul_sub,h.eigen_raw hp hψ,smul_comm]
  rw [mix,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,hv,
    ContinuousLinearMap.smul_apply,add_comm,← sub_sub,he,← sub_smul,← Complex.ofReal_sub]
  congr 2
  ring

omit h hp in
theorem off_active {i : ℂ} (hi : i ∈ J) (x : H) (hx : U x = i • x) :
    ⟪x,offVector U ψ J p⟫ =
      ((‖witness U ψ J p‖⁻¹ * threshold (atom U ψ) J p:ℝ):ℂ) * ⟪x,axis U ψ i⟫ := by
  rw [offVector,inner_smul_right,Complex.ofReal_mul,Complex.ofReal_inv,mul_assoc]
  rw [witness,clipped_active U ψ J _ hi x hx]

theorem extremal (R : H →L[ℂ] H) (hR : BranchState U R) :
    let v := offVector U ψ J p
    (⟪v,R v⟫).re ≤ (⟪v,onState U ψ J p v⟫).re := by
  intro v
  let c := ‖witness U ψ J p‖⁻¹ * threshold (atom U ψ) J p
  have hc : 0 ≤ c := mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (h.strict hp).le
  have ha (x : H) (z : ℂ) (hx : ‖x‖ = 1) (hz : U x = z • x) : ‖⟪x,v⟫‖^2 ≤ c^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    unfold v offVector
    rw [inner_smul_right,norm_mul,norm_inv,Complex.norm_real,norm_norm]
    exact mul_le_mul_of_nonneg_left (clipped_bound U ψ J _ (h.strict hp) h.test x z hx hz)
      (inv_nonneg.mpr (norm_nonneg _))
  apply (invariant_cap hR ha).trans_eq
  rw [onState,ContinuousLinearMap.sum_apply,inner_sum,Complex.re_sum]
  calc
    _ = ∑ i ∈ J, share (atom U ψ) J p i * c^2 := by rw [← Finset.sum_mul,h.total,one_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [ContinuousLinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul,pure_test]
      have hh : ⟪axis U ψ i,v⟫ = (c:ℂ) := by
        rw [show v = offVector U ψ J p from rfl,off_active hi _ (axis_spec U ψ i).1,
          inner_self_eq_norm_sq_to_K,h.axis_unit hp i hi]
        simp [c]
      rw [hh,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]

theorem exact_blocks {ι : Type*} (b : HilbertBasis ι ℂ H)
    (hψ : ‖ψ‖ = 1) {z : ℂ} (hV : ∀ x, V x = z • x) (hq : p ≤ 1) :
    let d := level (atom U ψ) J p + p - 1
    IsLeast (jointCosts b V U ψ p) d ∧
    ∀ σ, ProgramState b V U p σ → singularNorm (rankOne ψ - dataMargin σ)/2 ≤ d →
      LeftBlock σ = ((1-p:ℝ):ℂ) • rankOne (offVector U ψ J p) ∧
      RightBlock σ = (p:ℂ) • onState U ψ J p := by
  refine optimal_certificate b hψ (h.off_unit hp hψ) hV hp hq (sub_nonneg.mpr h.lower)
    (h.off_pair hp hψ) (h.on_branch hp) (h.residual_eigen hp hψ) (h.extremal hp) ?_
  intro R hR hr
  exact phase_rigid J _ _ (h.axis_unit hp) (fun i _ => (axis_spec U ψ i).1) h.weights
    h.total (mul_pos (inv_pos.mpr (h.witness_pos hp hψ)) (h.strict hp))
    (fun _ hi => off_active hi) hR hr

#print axioms residual_eigen
#print axioms off_active
#print axioms extremal
#print axioms exact_blocks
end Active
end Detector.Marginal
