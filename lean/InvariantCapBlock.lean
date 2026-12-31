import InvariantCapRestricted

open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
namespace Detector.Marginal
open Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {A : H →L[ℂ] H} {K : Submodule ℂ H} {U : H ≃ₗᵢ[ℂ] H}

private theorem unit_roots (a : ℝ) : ∃ r s : ℂ, r + s = (a:ℂ) ∧ s*r = 1 := by
  have he (b : ℝ) : ∃ z : ℂ, z^2 = (b:ℂ) := by
    rcases le_total 0 b with h|h
    · exact ⟨(Real.sqrt b:ℂ),by rw [← Complex.ofReal_pow,Real.sq_sqrt h]⟩
    · refine ⟨Complex.I*(Real.sqrt (-b):ℂ),?_⟩
      rw [mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt (neg_nonneg.mpr h),
        Complex.ofReal_neg,neg_mul,one_mul,neg_neg]
  obtain ⟨z,hz⟩ := he (a^2-4)
  push_cast at hz
  refine ⟨(a+z)/2,(a-z)/2,by ring,?_⟩
  linear_combination -hz/4

/-- In a nontrivial reducing subspace where the identity is compact, U has
a normalized eigenvector. The quadratic equation comes from (1+U)* (1+U). -/
theorem unit_on_block (hc : ∀ B : H →L[ℂ] H, CompactAlong B K)
    (hk : IsClosed (K : Set H)) (hne : K ≠ ⊥)
    (hu : ∀ x ∈ K, U x ∈ K) (hv : ∀ x ∈ K, U.symm x ∈ K) :
    ∃ x ∈ K, ‖x‖ = 1 ∧ ∃ z : ℂ, U x = z • x := by
  let B := (1 : H →L[ℂ] H) + (U : H →L[ℂ] H)
  let A := ((1 : H →L[ℂ] H) + (U.symm : H →L[ℂ] H)).comp B
  have act (x : H) : A x = B x + U.symm (B x) := rfl
  have Bact (x : H) : B x = x + U x := rfl
  have ha (x y : H) : ⟪A x,y⟫ = ⟪B x,B y⟫ := by
    rw [act,inner_add_left,U.symm.inner_map_eq_flip,Bact y,inner_add_right]
    rfl
  have hb (x y : H) : ⟪x,A y⟫ = ⟪B x,B y⟫ := by
    rw [← inner_conj_symm,ha,inner_conj_symm]
  have hs (x y : H) : ⟪A x,y⟫ = ⟪x,A y⟫ := (ha x y).trans (hb x y).symm
  have hp (x : H) : 0 ≤ (⟪x,A x⟫).re := by
    rw [hb,show (⟪B x,B x⟫).re = ‖B x‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _]
    exact sq_nonneg _
  have hi (x : H) (hx : x ∈ K) : A x ∈ K := by
    have hx' : B x ∈ K := K.add_mem hx (hu x hx)
    exact K.add_mem hx' (hv _ hx')
  obtain ⟨x,hx,hx1,a,_,he⟩ := restricted_eigen (hc A) hs hp hk hi hne
  obtain ⟨r,s,hrs,hp'⟩ := unit_roots (a-2)
  have eq : U (U x) = ((a:ℂ)-2) • U x - x := by
    have h := congrArg U he
    rw [act,map_add,LinearIsometryEquiv.apply_symm_apply,Bact,map_add,map_smul] at h
    rw [sub_smul,← h]
    module
  by_cases hz : U x - r • x = 0
  · exact ⟨x,hx,hx1,r,sub_eq_zero.mp hz⟩
  let y := U x - r • x
  have hy : U y = s • y := by
    rw [Complex.ofReal_sub,Complex.ofReal_ofNat] at hrs
    dsimp only [y]
    rw [map_sub,map_smul,eq,← hrs,smul_sub,smul_smul,hp',one_smul,add_smul]
    abel
  have hy' : y ∈ K := K.sub_mem (hu _ hx) (K.smul_mem _ hx)
  exact ⟨(‖y‖:ℂ)⁻¹ • y,K.smul_mem _ hy',norm_smul_inv_norm (𝕜 := ℂ) hz,s,
    by rw [map_smul,hy,smul_comm]⟩

#print axioms unit_on_block
end Detector.Marginal
