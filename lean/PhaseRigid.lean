import PhaseRigidNormal

/-! Two normal states have equal trace. If their difference is positive,
then its trace vanishes and the two operators coincide. The proof uses
the selfadjoint square root and an arbitrary Hilbert basis. -/
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Marginal
open Detector.Return Detector.Trial
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : H ≃ₗᵢ[ℂ] H} {R S : H →L[ℂ] H}

theorem phase_project (J : Finset ℂ) (e : ℂ → H)
    (hn : ∀ i ∈ J, ‖e i‖ = 1) (he : ∀ i ∈ J, U (e i) = i • e i)
    (x : H) (i : ℂ) (hi : i ∈ J) :
    ⟪e i,x - ∑ j ∈ J, ⟪e j,x⟫ • e j⟫ = 0 := by
  classical
  rw [inner_sub_right,inner_sum,Finset.sum_eq_single_of_mem i hi]
  · rw [inner_smul_right,inner_self_eq_norm_sq_to_K,hn _ hi]
    simp
  · intro j hj hji
    have hz : ⟪e i,e j⟫ = 0 := PhaseWitness.cross_zero
      (σ := ContinuousLinearMap.id ℂ H) (hn _ hi) (he _ hi) (he _ hj)
      (Ne.symm hji) (fun _ => rfl)
    rw [inner_smul_right,hz,mul_zero]

variable [CompleteSpace H]

theorem phase_dominated (hR : NormalState R) (hS : NormalState S)
    (hd : ∀ x, 0 ≤ (⟪x,(R-S) x⟫).re) : R = S := by
  let B := R-S
  have hb (x y : H) : ⟪B x,y⟫ = ⟪x,B y⟫ := by
    simp only [B,ContinuousLinearMap.sub_apply,inner_sub_left,inner_sub_right,hR.1,hS.1]
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ H
  have ht : HasSum (fun i => (⟪b i,B (b i)⟫).re) 0 := by
    simpa only [B,ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re,sub_self] using
      ((density_iff b).mpr hR).2.2.sub ((density_iff b).mpr hS).2.2
  obtain ⟨A,ha,hs⟩ := operator_root B hb hd
  have he (i : ι) : A (b i) = 0 := by
    have hh := le_antisymm ((ht.summable.le_tsum i (fun j _ => hd (b j))).trans_eq ht.tsum_eq)
      (hd (b i))
    rw [← hs,← ha] at hh
    have hz : ‖A (b i)‖^2 = 0 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).trans hh
    simpa using hz
  apply ContinuousLinearMap.ext
  intro x
  have hz : A x = 0 := by
    have hm := A.hasSum (b.hasSum_repr x)
    simp only [map_smul,he,smul_zero] at hm
    exact hm.unique hasSum_zero
  have hu : B x = 0 := by rw [← hs,hz,map_zero]
  exact sub_eq_zero.mp hu

/-- One image Rv fixes the entire invariant density when the proposed
mixture saturates the trace and v has the given nonzero phase projections. -/
theorem phase_rigid (J : Finset ℂ) (e : ℂ → H) (t : ℂ → ℝ)
    (hn : ∀ i ∈ J, ‖e i‖ = 1) (he : ∀ i ∈ J, U (e i) = i • e i)
    (ht : ∀ i ∈ J, 0 < t i) (hs : ∑ i ∈ J, t i = 1)
    {v : H} {c : ℝ} (hc : 0 < c)
    (hv : ∀ i ∈ J, ∀ x, U x = i • x → ⟪x,v⟫ = (c:ℂ)*⟪x,e i⟫)
    (hR : BranchState U R)
    (hr : R v = (∑ i ∈ J, (t i:ℂ) • rankOne (e i)) v) :
    R = ∑ i ∈ J, (t i:ℂ) • rankOne (e i) := by
  let T := ∑ i ∈ J, (t i:ℂ) • rankOne (e i)
  have ht' : BranchState U T := phase_normal J e t hn he ht hs
  let B := R-T
  have hb (x y : H) : ⟪B x,y⟫ = ⟪x,B y⟫ := by
    simp only [B,ContinuousLinearMap.sub_apply,inner_sub_left,inner_sub_right,hR.1.1,ht'.1.1]
  have hz (i : ℂ) (hi : i ∈ J) : B (e i) = 0 := by
    exact sub_eq_zero.mpr (phase_agree (he i hi) hc (hv i hi) hR ht' hr)
  apply phase_dominated hR.1 ht'.1
  intro x
  let w := x - ∑ j ∈ J, ⟪e j,x⟫ • e j
  have hw : B w = B x := by
    rw [show w = x - ∑ j ∈ J, ⟪e j,x⟫ • e j from rfl,map_sub,map_sum,
      Finset.sum_eq_zero,sub_zero]
    intro j hj
    rw [map_smul,hz j hj,smul_zero]
  have heq : T w = 0 := by
    unfold T
    rw [ContinuousLinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro j hj
    have hp : ⟪e j,w⟫ = 0 := phase_project J e hn he x j hj
    change (t j:ℂ) • (⟪e j,w⟫ • e j) = 0
    rw [hp,zero_smul,smul_zero]
  have hh : ⟪x,B x⟫ = ⟪w,R w⟫ := by
    rw [← hb,← hw,hb,← hw]
    simp only [B,ContinuousLinearMap.sub_apply,heq,sub_zero]
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℂ H
  change 0 ≤ (⟪x,B x⟫).re
  rw [hh]
  exact ((density_iff b).mpr hR.1).2.1 w

#print axioms phase_project
#print axioms phase_dominated
#print axioms phase_rigid
end Detector.Marginal
