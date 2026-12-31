import CostAttainLimit

/-! Restore escaped mass with an invariant state, increasing all populations. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
namespace Detector.Marginal
open Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ψ : H} {ρ τ : H →L[ℂ] H} {p d : ℝ} {V U : H ≃ₗᵢ[ℂ] H}

theorem fill_branch (L : Ultrafilter ℕ) {A : ℕ → H →L[ℂ] H}
    (ha : ∀ n, BranchState U (A n)) :
    ∃ (B : H →L[ℂ] H) (f : H → ℝ), BranchState U B ∧
      (∀ x, Tendsto (fun n => (⟪x,A n x⟫).re) L (𝓝 (f x))) ∧
      ∀ x, f x ≤ (⟪x,B x⟫).re := by
  obtain ⟨C,ht,hs⟩ := normal_limit L (fun n => (ha n).1)
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ H
  have hD (n : ℕ) := (density_iff b).mpr (ha n).1
  have hd (x : H) : Tendsto (fun n => (⟪x,A n x⟫).re) L (𝓝 (⟪x,C x⟫).re) := by
    rw [← hs]
    exact (Complex.continuous_re.continuousAt.tendsto.comp (ht x x)).congr'
      (Filter.Eventually.of_forall fun n => congrArg Complex.re ((ha n).1.1 x x))
  have hp (x : H) : 0 ≤ (⟪x,C x⟫).re :=
    ge_of_tendsto (hd x) (Filter.Eventually.of_forall fun n => (hD n).2.1 x)
  have hc (x : H) : U (C x) = C (U x) := by
    apply ext_inner_right ℂ
    intro y
    obtain ⟨z,rfl⟩ := U.surjective y
    rw [U.inner_map_map]
    apply tendsto_nhds_unique (ht x z)
    apply (ht (U x) (U z)).congr'
    exact Filter.Eventually.of_forall fun n => by dsimp only; rw [← (ha n).2,U.inner_map_map]
  let a := fun i : ι => (⟪b i,C (b i)⟫).re
  have hb (s : Finset ι) : ∑ i ∈ s, a i ≤ 1 := by
    have hl : Tendsto (fun n => ∑ i ∈ s, (⟪b i,A n (b i)⟫).re) L (𝓝 (∑ i ∈ s, a i)) :=
      tendsto_finset_sum s (fun i _ => hd (b i))
    apply le_of_tendsto hl
    exact Filter.Eventually.of_forall fun n => by
      have h := (hD n).2.2
      exact (h.summable.sum_le_tsum s (fun i _ => (hD n).2.1 _)).trans_eq h.tsum_eq
  have hsum := (summable_of_sum_le (show 0 ≤ a from fun i => hp _) hb).hasSum
  let r : ℝ := 1 - ∑' i, a i
  have hr : 0 ≤ r := sub_nonneg.mpr (hasSum_le_of_sum_le hsum hb)
  let B := C + (r:ℂ) • A 0
  have eq (x : H) : (⟪x,B x⟫).re = (⟪x,C x⟫).re + r * (⟪x,A 0 x⟫).re := by
    simp only [B,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      inner_add_right,inner_smul_right,Complex.add_re,Complex.re_ofReal_mul]
  have ge (x : H) : (⟪x,C x⟫).re ≤ (⟪x,B x⟫).re := by
    rw [eq]
    exact le_add_of_nonneg_right (mul_nonneg hr ((hD 0).2.1 x))
  refine ⟨B,_,⟨(density_iff b).mp ⟨?_,fun x => (hp x).trans (ge x),?_⟩,?_⟩,hd,ge⟩
  · intro x y
    simp only [B,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
      hs,(ha 0).1.1]
  · simp only [eq]
    have hh := hsum.add ((hD 0).2.2.mul_left r)
    rw [mul_one,show (∑' i, a i) + r = 1 by dsimp [r];ring] at hh
    exact hh
  · intro x
    simp only [B,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      map_add,map_smul,hc,(ha 0).2]

#print axioms fill_branch
end Detector.Marginal
