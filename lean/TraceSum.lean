import TwoLimits

/-! Absolute convergence of bounded-observable expectations and evaluation
on rank-one tests for an arbitrary ensemble. -/
noncomputable section
open scoped ComplexInnerProductSpace
namespace Detector.Return

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι : Type} {p : ι → ℝ} {e : ι → H}

theorem trace_sum (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1) (he : ∀ i, ‖e i‖ = 1)
    (A : H →L[ℂ] H) (hA : ‖A‖ ≤ 1) :
    Summable (fun i => (p i : ℂ) * ⟪e i,A (e i)⟫) := by
  apply Summable.of_norm_bounded p hs.summable
  intro i
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp i)]
  refine mul_le_of_le_one_right (hp i) ((norm_inner_le_norm _ _).trans ?_)
  rw [he, one_mul]
  exact (A.le_opNorm (e i)).trans (by rw [he, mul_one]; exact hA)

theorem eval_sum {σ : H →L[ℂ] H}
    (hv : ∀ v, HasSum (fun i => (p i : ℂ) • (⟪e i,v⟫ • e i)) (σ v))
    (u : H) : HasSum (fun i => p i * ‖⟪u,e i⟫‖^2) (⟪u,σ u⟫).re := by
  apply (ensemble_test hv u).congr_fun
  intro i
  rw [norm_inner_symm]

#print axioms trace_sum
#print axioms eval_sum
end Detector.Return
end
