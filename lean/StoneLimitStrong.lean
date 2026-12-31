import AffineEvolutionDomain

/-! Strong limits of a sequence of approximating unitary groups.
Both time directions are used to prove surjectivity. The orbit estimate
on the operator domain persists in the limit with its factor |t|. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Stone
open Detector.Generator
set_option maxHeartbeats 1200000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {K : H → H → Prop} {A : ℕ → H →L[ℂ] H} {U : ℕ → ℝ → H ≃ₗᵢ[ℂ] H}
  {G : ℝ → H ≃ₗᵢ[ℂ] H}

theorem orbit_cauchy {x y : H}
    (hx : Tendsto (fun n => A n x) atTop (𝓝 y))
    (hc : ∀ n m t x, ‖U n t x - U m t x‖ ≤ |t| * ‖A n x - A m x‖) (t : ℝ) :
    CauchySeq (fun n => U n t x) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hpos : 0 < |t|+1 := by positivity
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq (ε/(|t|+1)) (by positivity)
  refine ⟨N, fun n hn m hm => ?_⟩
  have he := (lt_div_iff₀ hpos).mp (hN n hn m hm)
  rw [dist_eq_norm,mul_comm] at he
  rw [dist_eq_norm]
  exact (hc n m t x).trans_lt ((mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans_lt he)

theorem orbit_inverse
    (hU : ∀ n, Autonomous (fun x y => y = A n x) (U n)) (n : ℕ) (t : ℝ) (x : H) :
    (U n t).symm x = U n (-t) x := by
  apply (U n t).injective
  rw [LinearIsometryEquiv.apply_symm_apply,← (hU n).add,add_neg_cancel,(hU n).zero]

theorem strong_group [CompleteSpace H]
    (hd : Dense {x | ∃ y, K x y})
    (ha : ∀ x y, K x y → Tendsto (fun n => A n x) atTop (𝓝 y))
    (hU : ∀ n, Autonomous (fun x y => y = A n x) (U n))
    (hc : ∀ n m t x, ‖U n t x - U m t x‖ ≤ |t| * ‖A n x - A m x‖) :
    ∃ G : ℝ → H ≃ₗᵢ[ℂ] H, ∀ t x, Tendsto (fun n => U n t x) atTop (𝓝 (G t x)) := by
  have hdense (t : ℝ) (x : H) (hx : ∃ y, K x y) :
      ∃ z, Tendsto (fun n => U n t x) atTop (𝓝 z) := by
    obtain ⟨y,hy⟩ := hx
    exact cauchySeq_tendsto_of_complete (orbit_cauchy (ha x y hy) hc t)
  have hi (t : ℝ) : ∃ V : H ≃ₗᵢ[ℂ] H,
      ∀ x, Tendsto (fun n => U n t x) atTop (𝓝 (V x)) := by
    have hb (x : H) (hx : ∃ y, K x y) :
        ∃ z, Tendsto (fun n => (U n t).symm x) atTop (𝓝 z) := by
      simp_rw [orbit_inverse hU]
      exact hdense (-t) x hx
    obtain ⟨V,hV,_⟩ := strong_unitary hd (fun n => U n t) (hdense t) hb
    exact ⟨V,hV⟩
  exact Classical.axiomOfChoice hi

theorem strong_zero
    (hU : ∀ n, Autonomous (fun x y => y = A n x) (U n))
    (hg : ∀ t x, Tendsto (fun n => U n t x) atTop (𝓝 (G t x))) (x : H) :
    G 0 x = x := by
  apply tendsto_nhds_unique (hg 0 x)
  exact tendsto_const_nhds.congr (fun n => ((hU n).zero x).symm)

theorem strong_add
    (hU : ∀ n, Autonomous (fun x y => y = A n x) (U n))
    (hg : ∀ t x, Tendsto (fun n => U n t x) atTop (𝓝 (G t x))) (t s : ℝ) (x : H) :
    G (t+s) x = G t (G s x) := by
  apply tendsto_nhds_unique (hg (t+s) x)
  apply (hg t (G s x)).congr_dist
  refine (tendsto_iff_dist_tendsto_zero.mp (hg s x)).congr fun n => ?_
  dsimp only
  rw [(hU n).add,(U n t).isometry.dist_eq]
  exact dist_comm _ _

theorem strong_error
    (hc : ∀ n m t x, ‖U n t x - U m t x‖ ≤ |t| * ‖A n x - A m x‖)
    (hg : ∀ t x, Tendsto (fun n => U n t x) atTop (𝓝 (G t x)))
    {x y : H} (hx : Tendsto (fun n => A n x) atTop (𝓝 y)) (n : ℕ) (t : ℝ) :
    ‖G t x - U n t x‖ ≤ |t| * ‖y - A n x‖ := by
  exact le_of_tendsto_of_tendsto'
    ((hg t x).sub tendsto_const_nhds).norm
    ((hx.sub tendsto_const_nhds).norm.const_mul |t|) (fun m => hc m n t x)

#print axioms orbit_cauchy
#print axioms orbit_inverse
#print axioms strong_group
#print axioms strong_zero
#print axioms strong_add
#print axioms strong_error
end Detector.Stone
