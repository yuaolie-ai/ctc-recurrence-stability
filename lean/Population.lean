import Autonomous42

/-! Born probability bounds for one or two mutually exclusive tests.
The ensemble need not be finite or orthogonal. -/
open Detector.Return
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Marginal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : H →L[ℂ] H} {a b : H}

theorem one_test [CompleteSpace H] (hs : NormalState ρ) (ha : ‖a‖ = 1) :
    (⟪a,ρ a⟫).re ≤ 1 := by
  obtain ⟨_,ι,_,p,e,hp,ht,he,hv⟩ := hs
  refine hasSum_le ?_ (eval_sum hv a) ht
  intro i
  refine mul_le_of_le_one_right (hp i) ?_
  have hn := norm_inner_le_norm (𝕜 := ℂ) a (e i)
  rw [ha,he,one_mul] at hn
  simpa using pow_le_pow_left₀ (norm_nonneg _) hn 2

theorem pair_test [CompleteSpace H] (hs : NormalState ρ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (ho : ⟪a,b⟫ = 0) : (⟪a,ρ a⟫).re + (⟪b,ρ b⟫).re ≤ 1 := by
  obtain ⟨_,ι,_,p,e,hp,ht,he,hv⟩ := hs
  refine hasSum_le ?_ ((eval_sum hv a).add (eval_sum hv b)) ht
  intro i
  rw [← mul_add]
  refine mul_le_of_le_one_right (hp i) ?_
  have h := Trial.pythagoras ha hb ho (e i)
  rw [Trial.projection_sq ha hb ho,he,one_pow] at h
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq h

#print axioms one_test
#print axioms pair_test
end Detector.Marginal
