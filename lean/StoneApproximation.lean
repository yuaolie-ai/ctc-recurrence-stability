import StoneRegular

/-! Bounded commuting averages of the two imaginary resolvent regularizations. -/

open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 170000
namespace Detector.Stone
open Detector.Generator
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {K : H → H → Prop}

variable (hk : AdjGraph K) (hd : Dense {x | ∃ y, K x y})

theorem contract_limit (R : ℕ → H →L[ℂ] H) (hc : ∀ n x, ‖R n x‖ ≤ ‖x‖)
    {s : Set H} (hs : Dense s) (hl : ∀ x ∈ s, Tendsto (fun n => R n x) atTop (𝓝 x))
    (x : H) : Tendsto (fun n => R n x) atTop (𝓝 x) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨z,hz,hdz⟩ := Metric.mem_closure_iff.mp (hs x) (ε/3) (by linarith)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (hl z hz) (ε/3) (by linarith)
  refine ⟨N,fun n hn => ?_⟩
  have hle : dist (R n x) (R n z) ≤ dist x z := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact hc n _
  have hz' := hN n hn
  have ht := dist_triangle (R n x) (R n z) x
  have hu := dist_triangle (R n z) z x
  rw [dist_comm z x] at hu
  linarith

include hk hd
theorem reg_strong {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (P : ∀ n, Reg K (r n)) (Q : ∀ n, Reg K (-(r n))) (x : H) :
    Tendsto (fun n => (P n).R x) atTop (𝓝 x) := by
  apply contract_limit (fun n => (P n).R) (fun n => (P n).contract) hd _ x
  rintro v ⟨w,hw⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun n => norm_nonneg _) (fun n =>
    (P n).estimate (Reg.on_graph hk (P n) (Q n) hw)) ?_
  simpa only [abs_zero,zero_mul] using hr.abs.mul_const ‖w‖

theorem approximants (hr : ∀ r : ℝ, r ≠ 0 → Nonempty (Reg K r)) :
    ∃ A : ℕ → H →L[ℂ] H, (∀ n x y, ⟪x,A n y⟫ = ⟪A n x,y⟫) ∧
      (∀ n m x, A n (A m x) = A m (A n x)) ∧
      (∀ x y, K x y → Tendsto (fun n => A n x) atTop (𝓝 y)) := by
  let r := fun n : ℕ => 1/((n:ℝ)+1)
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let P := fun n => Classical.choice (hr (r n) (by dsimp [r]; positivity))
  let Q := fun n => Classical.choice (hr (-(r n)) (by apply neg_ne_zero.mpr; dsimp [r]; positivity))
  let PP : ∀ n, Reg K (- -r n) := fun n => by rw [neg_neg]; exact P n
  let A := fun n => (2:ℂ)⁻¹ • ((P n).B + (Q n).B)
  refine ⟨A,?_,?_,?_⟩
  · intro n x y
    have h1 := Reg.dual_B hk (P n) (Q n) x y
    have h2 := Reg.dual_B hk (P n) (Q n) y x
    have h3 : ⟪x,(P n).B y⟫ = ⟪(Q n).B x,y⟫ := by
      rw [← inner_conj_symm,h2,inner_conj_symm]
    simp only [A,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,inner_smul_left,
      inner_smul_right,inner_add_left,inner_add_right,h1,h3,map_inv₀,map_ofNat,add_comm]
  · intro n m x
    simp only [A,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,map_smul,map_add]
    rw [Reg.commute hk (P n) (Q n) (P m) (Q m),Reg.commute hk (P n) (Q n) (Q m) (PP m),
        Reg.commute hk (Q n) (PP n) (P m) (Q m),Reg.commute hk (Q n) (PP n) (Q m) (PP m)]
    module
  · intro x y hxy
    have hp := reg_strong hk hd ht P Q y
    have hq := reg_strong hk hd (show Tendsto (fun n => -r n) atTop (𝓝 0) by
      simpa using ht.neg) Q PP y
    have he : (2:ℂ)⁻¹ • (y+y) = y := by
      rw [← two_smul ℂ y,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
    have hh := (hp.add hq).const_smul (2:ℂ)⁻¹
    rw [he] at hh
    exact hh.congr (fun n => by
      simp only [A,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
        Reg.on_graph hk (P n) (Q n) hxy,Reg.on_graph hk (Q n) (PP n) hxy])

#print axioms contract_limit
#print axioms reg_strong
#print axioms approximants
end Detector.Stone
