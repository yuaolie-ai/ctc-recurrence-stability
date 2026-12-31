import LatResolvent
import MeasureStrong

/-! Hard spectral cutoffs recover the entire unbounded graph. After
composition with the resolvent the error is supported on the tail and
is bounded uniformly, so no moment hypothesis is needed for the test. -/
open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Spectral
open Detector.Generator Detector.Stone
variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : Model X H} {r : X → ℂ} {e : X → ℝ} {K : H → H → Prop}

theorem cut_identity (P : Reg K 1) (hR : Rep M r P.R)
    (he : ∀ x, ∀ᵐ z ∂M.μ x, (1+Complex.I*(e z:ℂ))*r z=1)
    {L : ℕ → H →L[ℂ] H}
    (hL : ∀ n : ℕ, Rep M (fun z => if |e z| ≤ (n:ℝ) then (e z:ℂ) else 0) (L n))
    (u : H) : Tendsto (fun n => P.R u + Complex.I • L n (P.R u)) atTop (𝓝 u) := by
  obtain ⟨C,hC,hb⟩ := hR.bound
  let F := fun (n : ℕ) (z : X) =>
    r z + Complex.I * ((if |e z| ≤ (n:ℝ) then (e z:ℂ) else 0) * r z) - 1
  have hr (n : ℕ) : Rep M (F n) (P.R + Complex.I • (L n * P.R) - 1) :=
    (hR.add (((hL n).mul hR).scale Complex.I)).sub (Rep.one M)
  have hzero (z : X) (hz : (1+Complex.I*(e z:ℂ))*r z=1) (n : ℕ)
      (hn : |e z| ≤ (n:ℝ)) : F n z = 0 := by
    unfold F
    rw [if_pos hn]
    linear_combination hz
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply Rep.strong_zero hr u (C+1)
  · apply Eventually.of_forall
    intro n
    filter_upwards [he u] with z hz
    by_cases hn : |e z| ≤ (n:ℝ)
    · rw [hzero z hz n hn,norm_zero]
      positivity
    unfold F
    rw [if_neg hn,zero_mul,mul_zero,add_zero]
    exact (norm_sub_le _ _).trans (add_le_add (hb z) (norm_one (α := ℂ)).le)
  · filter_upwards [he u] with z hz
    obtain ⟨N,hN⟩ := exists_nat_gt |e z|
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hzero z hz n (hN.le.trans (Nat.cast_le.mpr hn))).symm

theorem cut_graph (hk : AdjGraph K) (P : Reg K 1) (hR : Rep M r P.R)
    (he : ∀ x, ∀ᵐ z ∂M.μ x, (1+Complex.I*(e z:ℂ))*r z=1)
    {L : ℕ → H →L[ℂ] H}
    (hL : ∀ n : ℕ, Rep M (fun z => if |e z| ≤ (n:ℝ) then (e z:ℂ) else 0) (L n))
    (x y : H) : K x y ↔ Tendsto (fun n => L n x) atTop (𝓝 y) := by
  constructor
  · intro hxy
    have ht := cut_identity P hR he hL (x + Complex.I • y)
    simp only [reg_solve hk P hxy] at ht
    have hl := (ht.sub (tendsto_const_nhds (x := x))).const_smul (-Complex.I)
    simpa only [add_sub_cancel_left,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul] using hl
  · intro ht
    have hc (n : ℕ) : P.R * L n = L n * P.R := by
      apply (hR.mul (hL n)).unique
      simpa only [mul_comm] using (hL n).mul hR
    have hh : P.R (x + Complex.I • y) = x := by
      apply tendsto_nhds_unique ((P.R.continuous.tendsto _).comp
        ((tendsto_const_nhds (x := x)).add (ht.const_smul Complex.I)))
      apply (cut_identity P hR he hL x).congr
      intro n
      change _ = P.R (x + Complex.I • L n x)
      rw [map_add,map_smul,← ContinuousLinearMap.mul_apply,← hc,ContinuousLinearMap.mul_apply]
    have hg := P.graph (x + Complex.I • y)
    have hh' := reg_eq P (x + Complex.I • y)
    rw [hh,add_right_inj] at hh'
    rw [hh,smul_right_injective H Complex.I_ne_zero hh'] at hg
    exact hg

#print axioms cut_identity
#print axioms cut_graph
end Detector.Spectral
