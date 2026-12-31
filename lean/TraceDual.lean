import EffectTest
import Reflection
import RotateTest
import TraceSum

/-! Norm of the difference of two normal functionals on B(H).
The reference is pure. The supremum includes arbitrary complex contractions. -/
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type} {p : ι → ℝ} {e : ι → H} {σ : H →L[ℂ] H} {ψ : H}

def dualTests (ψ : H) (p : ι → ℝ) (e : ι → H) : Set ℝ :=
  {r | ∃ A : H →L[ℂ] H, ‖A‖ ≤ 1 ∧
    r = ‖⟪ψ,A ψ⟫ - ∑' i, (p i : ℂ) * ⟪e i,A (e i)⟫‖}

theorem dual_upper (hψ : ‖ψ‖ = 1)
    (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1) (he : ∀ i, ‖e i‖ = 1)
    (hv : ∀ v, HasSum (fun i => (p i : ℂ) • (⟪e i,v⟫ • e i)) (σ v)) :
    ∀ r ∈ dualTests ψ p e, r ≤ 2 * distance ψ σ := by
  rintro _ ⟨A,hA,rfl⟩
  let t := ∑' i, (p i : ℂ) * ⟪e i,A (e i)⟫
  obtain ⟨b,B,hb,hB,hpos⟩ := rotate_test A hA (⟪ψ,A ψ⟫ - t)
  obtain ⟨u,hu,huψ,hue⟩ := effect_test B hpos ψ
  have ht := Complex.hasSum_re ((trace_sum hp hs he A hA).hasSum.mul_left b)
  have hle : (⟪u,σ u⟫).re ≤ (1 + (b*t).re) / 2 := by
    refine hasSum_le ?_ (eval_sum hv u) ((hs.add ht).div_const 2)
    intro i
    have h := mul_le_mul_of_nonneg_left (hue (e i)) (hp i)
    rw [hB,he,one_pow] at h
    rw [mul_left_comm b,Complex.re_ofReal_mul]
    exact h.trans (by apply le_of_eq; ring)
  have htest := (le_abs_self _).trans (test_le ψ σ u hu)
  rw [norm_inner_symm,huψ,hB,hψ,one_pow] at htest
  rw [← hb,mul_sub,Complex.sub_re]
  linarith

omit [CompleteSpace H] in
theorem dual_attain (hψ : ‖ψ‖ = 1) (hs : HasSum p 1) (he : ∀ i, ‖e i‖ = 1)
    (hv : ∀ v, HasSum (fun i => (p i : ℂ) • (⟪e i,v⟫ • e i)) (σ v))
    (u : H) (hu : ‖u‖ ≤ 1) :
    2 * |‖⟪ψ,u⟫‖^2 - (⟪u,σ u⟫).re| ∈ dualTests ψ p e := by
  obtain ⟨A,hA,ha⟩ := reflect_test u hu
  have ht : HasSum (fun i => (p i : ℂ) * ⟪e i,A (e i)⟫)
      ((2 * (⟪u,σ u⟫).re - 1 : ℝ) : ℂ) := by
    apply (Complex.hasSum_ofReal.mpr (((eval_sum hv u).mul_left 2).sub hs)).congr_fun
    intro i
    rw [ha,he,one_pow,← Complex.ofReal_mul]
    congr 1
    ring
  refine ⟨A,hA,?_⟩
  rw [ht.tsum_eq,ha,hψ,one_pow,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    norm_inner_symm ψ u,show 2*‖⟪u,ψ⟫‖^2-1-(2*(⟪u,σ u⟫).re-1) =
      2*(‖⟪u,ψ⟫‖^2-(⟪u,σ u⟫).re) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]

/-- The result holds for every ensemble realizing the same operator. -/
theorem trace_dual (hψ : ‖ψ‖ = 1)
    (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1) (he : ∀ i, ‖e i‖ = 1)
    (hv : ∀ v, HasSum (fun i => (p i : ℂ) • (⟪e i,v⟫ • e i)) (σ v)) :
    sSup (dualTests ψ p e) = 2 * distance ψ σ := by
  have hu := dual_upper hψ hp hs he hv
  apply le_antisymm
  · exact csSup_le ⟨_,dual_attain hψ hs he hv 0 (by simp)⟩ hu
  have hd : distance ψ σ ≤ sSup (dualTests ψ p e) / 2 := by
    apply distance_le
    intro u hn
    have ht := le_csSup (show BddAbove (dualTests ψ p e) from ⟨_,fun _ h => hu _ h⟩)
      (dual_attain hψ hs he hv u hn)
    linarith
  linarith

#print axioms dual_upper
#print axioms dual_attain
#print axioms trace_dual
end Detector.Return
