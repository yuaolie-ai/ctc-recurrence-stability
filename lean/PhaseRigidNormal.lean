import CostAttainFock

/-! Invariant finite phase mixtures and a test that gives equality on a
distinguished ray of each phase sector, even for degenerate phases. -/
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Marginal
open Detector.Return Detector.Trial
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : H ≃ₗᵢ[ℂ] H} {R S : H →L[ℂ] H}

theorem phase_pure {a : H} {z : ℂ} (he : U a = z • a) (x : H) :
    U (rankOne a x) = rankOne a (U x) := by
  have h : mixture a a = rankOne a := by
    apply ContinuousLinearMap.ext
    intro v
    rw [mixture_apply,projection_apply]
    change ((1/2:ℝ):ℂ) • (⟪a,v⟫ • a + ⟪a,v⟫ • a) = ⟪a,v⟫ • a
    push_cast
    module
  rw [← h]
  exact mixture_fixed he he x

theorem phase_normal (J : Finset ℂ) (e : ℂ → H) (t : ℂ → ℝ)
    (hn : ∀ i ∈ J, ‖e i‖ = 1) (he : ∀ i ∈ J, U (e i) = i • e i)
    (ht : ∀ i ∈ J, 0 < t i) (hs : ∑ i ∈ J, t i = 1) :
    BranchState U (∑ i ∈ J, (t i:ℂ) • rankOne (e i)) := by
  classical
  refine ⟨⟨?_,↥J,inferInstance,fun i => t i,fun i => e i,fun i => (ht _ i.2).le,
    ?_,fun i => hn _ i.2,?_⟩,?_⟩
  · intro x y
    rw [ContinuousLinearMap.sum_apply,ContinuousLinearMap.sum_apply,sum_inner,inner_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,inner_smul_left,
      inner_smul_right,Complex.conj_ofReal,(normal_pure (hn _ hi)).1]
  · convert hasSum_fintype (fun i : ↥J => t i) using 1
    exact hs.symm.trans (Finset.sum_attach J t).symm
  · intro x
    convert hasSum_fintype (fun i : ↥J => (t i:ℂ) • (⟪e i,x⟫ • e i)) using 1
    rw [ContinuousLinearMap.sum_apply]
    exact (Finset.sum_attach J (fun i => (t i:ℂ) • (⟪e i,x⟫ • e i))).symm
  · intro x
    rw [ContinuousLinearMap.sum_apply,ContinuousLinearMap.sum_apply,map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,map_smul,
      phase_pure (he _ hi)]

theorem phase_agree {v a : H} {i : ℂ} {c : ℝ}
    (he : U a = i • a) (hc : 0 < c)
    (hv : ∀ x, U x = i • x → ⟪x,v⟫ = (c:ℂ)*⟪x,a⟫)
    (hR : BranchState U R) (hS : BranchState U S) (hr : R v = S v) :
    R a = S a := by
  let B := R-S
  have hb (x y : H) : ⟪B x,y⟫ = ⟪x,B y⟫ := by
    simp only [B,ContinuousLinearMap.sub_apply,inner_sub_left,inner_sub_right,hR.1.1,hS.1.1]
  have hz : B v = 0 := sub_eq_zero.mpr hr
  have hu (x : H) (hx : U x = i • x) : U (B x) = i • B x := by
    simp only [B,ContinuousLinearMap.sub_apply,map_sub,hR.2,hS.2,hx,map_smul,smul_sub]
  have h := hv (B (B a)) (hu _ (hu _ he))
  rw [hb,hz,inner_zero_right,hb] at h
  have heq : B a = 0 := (inner_self_eq_zero (𝕜 := ℂ)).mp
    ((mul_eq_zero.mp h.symm).resolve_left (Complex.ofReal_ne_zero.mpr hc.ne'))
  exact sub_eq_zero.mp heq

#print axioms phase_pure
#print axioms phase_normal
#print axioms phase_agree
end Detector.Marginal
