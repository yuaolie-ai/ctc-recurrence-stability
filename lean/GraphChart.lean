import TwoLimits
import Mathlib.Tactic.Module

/-! Explicit inverse of the linearized spectral equations on the full
degenerate space. The subspace orthogonal to the split pair may be infinite. -/
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Branch
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure Axis (P A : H →L[ℂ] H) (x y : H) (s : ℂ) : Prop where
  idem : ∀ z, P (P z) = P z
  px : P x = x
  py : P y = y
  nx : ‖x‖ = 1
  ny : ‖y‖ = 1
  orth : ⟪x,y⟫ = 0
  ne : s ≠ 0
  compress : ∀ z, P (A (P z)) = s • (⟪x,z⟫ • x - ⟪y,z⟫ • y)

namespace Axis
variable {P A : H →L[ℂ] H} {x y : H} {s : ℂ} (h : Axis P A x y s)
include h

theorem action : P (A x) = s • x := by
  have hy : ⟪y,x⟫ = 0 := by rw [← inner_conj_symm,h.orth,map_zero]
  simpa [h.px,hy,inner_self_eq_norm_sq_to_K,h.nx] using h.compress x

theorem adjust {w : H} (hw : P w = w) :
    let v := s⁻¹ • (⟪x,w⟫ • x + ((1/2:ℂ) * ⟪y,w⟫) • y - w)
    P v = v ∧ P (A v) - s • v + ⟪x,w⟫ • x = w := by
  let b := ⟪x,w⟫ • x + ((1/2:ℂ) * ⟪y,w⟫) • y - w
  have hb : P b = b := by simp [b,h.px,h.py,hw]
  have hx : ⟪x,b⟫ = 0 := by
    simp [b,inner_sub_right,inner_add_right,inner_smul_right,h.orth,
      inner_self_eq_norm_sq_to_K,h.nx]
  have hyx : ⟪y,x⟫ = 0 := by rw [← inner_conj_symm,h.orth,map_zero]
  have hy : ⟪y,b⟫ = -(1/2:ℂ) * ⟪y,w⟫ := by
    simp [b,inner_sub_right,inner_add_right,inner_smul_right,hyx,
      inner_self_eq_norm_sq_to_K,h.ny]
    ring
  have hg := h.compress b
  rw [hb,hx,hy] at hg
  change P (s⁻¹ • b) = s⁻¹ • b ∧
    P (A (s⁻¹ • b)) - s • s⁻¹ • b + ⟪x,w⟫ • x = w
  rw [map_smul,hb,map_smul,map_smul,hg,inv_smul_smul₀ h.ne,smul_inv_smul₀ h.ne]
  refine ⟨rfl,?_⟩
  dsimp [b]
  module

/-- Solve the linearization. The complement is obtained first, followed by
a scalar energy correction and the other components in the degenerate shell. -/
theorem chart :
    ∃ (D : H →L[ℂ] H) (l : H →L[ℂ] ℂ), ∀ z,
      (D z - P (D z)) + P (A (D z)) - s • P (D z) - l z • x = z := by
  let Q := ContinuousLinearMap.id ℂ H - P
  let M := P - P.comp (A.comp Q)
  let u := (innerSL ℂ x).comp M
  let v := (innerSL ℂ y).comp M
  let N := s⁻¹ • (u.smulRight x + ((1/2:ℂ) • v).smulRight y - M)
  refine ⟨Q + N, -u, ?_⟩
  intro z
  have hw : P (M z) = M z := by simp [M,h.idem]
  have hn : P (N z) = N z ∧
      P (A (N z)) - s • N z + u z • x = M z := h.adjust hw
  have hq : P (Q z) = 0 := by simp [Q,h.idem]
  have hp : P ((Q + N) z) = N z := by simp [hq,hn.1]
  rw [hp,ContinuousLinearMap.add_apply,map_add,map_add,ContinuousLinearMap.neg_apply,
    neg_smul,sub_neg_eq_add]
  calc
    _ = Q z + P (A (Q z)) + (P (A (N z)) - s • N z + u z • x) := by abel
    _ = _ := by
      rw [hn.2]
      change z - P z + P (A (Q z)) + (P z - P (A (Q z))) = z
      abel

#print axioms action
#print axioms adjust
#print axioms chart
end Axis
end Detector.Branch
