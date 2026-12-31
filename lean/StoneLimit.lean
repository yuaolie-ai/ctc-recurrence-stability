import StoneLimitStrong

/-! Identification of the limiting generator from the strong approximation.
The factor |t| in the orbit bound cancels the denominator in the
difference quotient, uniformly for t ≠ 0. This directly gives the strong
derivative at zero on the domain. Selfadjointness excludes any extra
vectors from the generator graph. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Stone
open Detector.Generator
set_option maxHeartbeats 1200000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {K : H → H → Prop} {A : ℕ → H →L[ℂ] H} {U : ℕ → ℝ → H ≃ₗᵢ[ℂ] H}
  {G : ℝ → H ≃ₗᵢ[ℂ] H}

theorem strong_derivative
    (hU : ∀ n, Autonomous (fun x y => y = A n x) (U n))
    (hc : ∀ n m t x, ‖U n t x - U m t x‖ ≤ |t| * ‖A n x - A m x‖)
    (hg : ∀ t x, Tendsto (fun n => U n t x) atTop (𝓝 (G t x)))
    {x y : H} (hx : Tendsto (fun n => A n x) atTop (𝓝 y)) :
    HasDerivAt (fun t => G t x) ((-Complex.I) • y) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add,strong_zero hU hg]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/3 := by linarith
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hx (ε/3) he).exists
  have d := ((hU n).generator x (A n x)).mp rfl
  rw [hasDerivAt_iff_tendsto_slope_zero] at d
  simp only [zero_add,(hU n).zero] at d
  filter_upwards [Metric.tendsto_nhds.mp d (ε/3) he,self_mem_nhdsWithin] with t ht hne
  have ht0 : t ≠ 0 := hne
  have e₁ : dist (t⁻¹ • (G t x - x)) (t⁻¹ • (U n t x - x)) < ε/3 := by
    rw [dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,norm_inv,
      Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (strong_error hc hg hx n t)
      (by positivity : 0 ≤ |t|⁻¹)).trans_lt ?_
    rw [inv_mul_cancel_left₀ (abs_ne_zero.mpr ht0),← dist_eq_norm,dist_comm]
    exact hn
  have e₂ : dist ((-Complex.I) • A n x) ((-Complex.I) • y) < ε/3 := by
    rw [dist_eq_norm,← smul_sub,norm_smul,norm_neg,Complex.norm_I,one_mul,← dist_eq_norm]
    exact hn
  apply (dist_triangle4 _ (t⁻¹ • (U n t x - x)) ((-Complex.I) • A n x) _).trans_lt
  dsimp only at ht ⊢
  linarith only [e₁,ht,e₂]

variable [CompleteSpace H]

theorem limit_group_approx (hk : AdjGraph K) (hd : Dense {x | ∃ y, K x y})
    (A : ℕ → H →L[ℂ] H)
    (ha : ∀ x y, K x y → Tendsto (fun n => A n x) atTop (𝓝 y))
    (U : ℕ → ℝ → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ n, Autonomous (fun x y => y = A n x) (U n))
    (hc : ∀ n m t x, ‖U n t x - U m t x‖ ≤ |t| * ‖A n x - A m x‖) :
    ∃ G : ℝ → H ≃ₗᵢ[ℂ] H, Autonomous K G ∧
      (∀ t x, Tendsto (fun n => U n t x) atTop (𝓝 (G t x))) ∧
      (∀ x y, K x y → ∀ n t, ‖G t x - U n t x‖ ≤ |t| * ‖y - A n x‖) := by
  obtain ⟨G,hg⟩ := strong_group hd ha hU hc
  have hz := strong_zero hU hg
  have hadd := strong_add hU hg
  have hder (x y : H) (hxy : K x y) := strong_derivative hU hc hg (ha x y hxy)
  refine ⟨G,⟨hz,hadd,strong_of_dense G hd ?_,identify hz hk hder⟩,hg,
    fun x y hxy => strong_error hc hg (ha x y hxy)⟩
  rintro x ⟨y,hxy⟩
  exact continuous_iff_continuousAt.mpr fun t => (time_shift hadd (hder x y hxy) t).continuousAt

theorem limit_group (hk : AdjGraph K) (hd : Dense {x | ∃ y, K x y})
    (A : ℕ → H →L[ℂ] H)
    (ha : ∀ x y, K x y → Tendsto (fun n => A n x) atTop (𝓝 y))
    (U : ℕ → ℝ → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ n, Autonomous (fun x y => y = A n x) (U n))
    (hc : ∀ n m t x, ‖U n t x - U m t x‖ ≤ |t| * ‖A n x - A m x‖) :
    ∃ G, Autonomous K G := by
  obtain ⟨G,hg,_⟩ := limit_group_approx hk hd A ha U hU hc
  exact ⟨G,hg⟩

#print axioms strong_derivative
#print axioms limit_group_approx
#print axioms limit_group
end Detector.Stone
