import DirectBound
import SingularGap

/-!
# Uniform separation from invariant states from two strong derivatives

The finite-step bound requires only unitarity and commutation. No spectral
continuation, operator norm derivative, or existence of an invariant density
is assumed. For a normal state the distance uses half the singular-value sum.
-/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {α β a b' : H} {U : ℝ → H ≃ₗᵢ[ℂ] H}

/-- Exact finite-step estimate for every bounded commuting operator. -/
theorem fixed_step_bound (W : H ≃ₗᵢ[ℂ] H) (σ : H →L[ℂ] H)
    (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) (hβα : ⟪β,α⟫ = 0)
    (hfix : ∀ v, W (σ v) = σ (W v)) :
    ‖⟪β,W α - α⟫‖ ≤ ‖rankOne α - σ‖ * (‖W α - α‖ + ‖W β - β‖) := by
  let X := rankOne α - σ
  have hX (v : H) : X v = ⟪α,v⟫ • α - σ v := rfl
  have hid : ⟪β,W α - α⟫ = ⟪W.symm β - β,X α⟫ - ⟪β,X (W α - α)⟫ := by
    have hu := W.inner_map_map (W.symm β) (X α)
    rw [W.apply_symm_apply] at hu
    rw [inner_sub_left,← hu,map_sub,inner_sub_right β (X (W α)),sub_sub_sub_cancel_right]
    rw [hX,hX,inner_self_eq_norm_sq_to_K,hα]
    simp only [RCLike.ofReal_one,one_pow,one_smul,map_sub,hfix,inner_sub_right,
      inner_smul_right,hβα,mul_zero]
    abel
  have hn : ‖W.symm β - β‖ = ‖W β - β‖ := by
    rw [← W.norm_map (W.symm β - β), map_sub, W.apply_symm_apply, norm_sub_rev]
  rw [hid]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (X.le_opNorm α) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (X.le_opNorm (W α - α)) (norm_nonneg _))).trans
  rw [hα,hβ,hn]
  change _ ≤ ‖X‖ * _
  exact le_of_eq (by ring)

/-- Every constant strictly below the first-order ratio is admissible. -/
theorem fixed_op_gap_of_lt
    (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) (hβα : ⟪β,α⟫ = 0)
    (h0 : ∀ x, U 0 x = x) (ha : HasDerivAt (fun t => U t α) a 0)
    (hb : HasDerivAt (fun t => U t β) b' 0)
    {c : ℝ} (hc : c * (‖a‖ + ‖b'‖) < ‖⟪β,a⟫‖) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ σ : H →L[ℂ] H, (∀ v, U t (σ v) = σ (U t v)) →
      c < ‖rankOne α - σ‖ := by
  have da : Tendsto (fun t : ℝ => t⁻¹ • (U t α - α)) (𝓝[≠] (0:ℝ)) (𝓝 a) := by
    simpa only [zero_add,h0] using ha.tendsto_slope_zero
  have db : Tendsto (fun t : ℝ => t⁻¹ • (U t β - β)) (𝓝[≠] (0:ℝ)) (𝓝 b') := by
    simpa only [zero_add,h0] using hb.tendsto_slope_zero
  have dh : Tendsto (fun t : ℝ => ‖⟪β,t⁻¹ • (U t α - α)⟫‖)
      (𝓝[≠] (0:ℝ)) (𝓝 ‖⟪β,a⟫‖) :=
    ((tendsto_const_nhds (x := β)).inner (𝕜 := ℂ) da).norm
  filter_upwards [((da.norm.add db.norm).const_mul c).eventually_lt dh hc] with t ht
  intro σ hfix
  by_contra! h
  have hw := fixed_step_bound (U t) σ hα hβ hβα hfix
  have hbnd := hw.trans (mul_le_mul_of_nonneg_right h (add_nonneg (norm_nonneg _)
    (norm_nonneg _)))
  simp only [← Complex.coe_smul (t⁻¹) (U t α - α),inner_smul_right,norm_smul,
    norm_mul,Complex.norm_real] at ht
  exact (not_le.mpr ht) (by
    convert mul_le_mul_of_nonneg_left hbnd (norm_nonneg t⁻¹) using 1
    ring)

theorem fixed_op_gap
    (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) (hβα : ⟪β,α⟫ = 0)
    (h0 : ∀ x, U 0 x = x) (ha : HasDerivAt (fun t => U t α) a 0)
    (hb : HasDerivAt (fun t => U t β) b' 0) (hn : ⟪β,a⟫ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ σ : H →L[ℂ] H,
      (∀ v, U t (σ v) = σ (U t v)) → c ≤ ‖rankOne α - σ‖ := by
  have hp := norm_pos_iff.mpr hn
  let c := ‖⟪β,a⟫‖ / (‖a‖ + ‖b'‖ + 1)
  have cp : 0 < c := div_pos hp (by positivity)
  have he : c * (‖a‖ + ‖b'‖ + 1) = ‖⟪β,a⟫‖ := div_mul_cancel₀ _ (by positivity)
  have hc : c * (‖a‖ + ‖b'‖) < ‖⟪β,a⟫‖ := by linarith only [he,cp]
  refine ⟨c,cp,?_⟩
  filter_upwards [fixed_op_gap_of_lt hα hβ hβα h0 ha hb hc] with t ht
  exact fun σ hfix => (ht σ hfix).le

/-- The pure-reference operational distance dominates the operator norm. -/
theorem pure_op_le_distance (hα : ‖α‖ = 1) {σ : H →L[ℂ] H} (hσ : NormalState σ) :
    ‖rankOne α - σ‖ ≤ distance α σ := by
  have hd : 0 ≤ distance α σ := (norm_nonneg _).trans (diff_unit α hσ hα)
  apply ContinuousLinearMap.opNorm_le_bound _ hd
  intro x
  by_cases hx : x = 0
  · simp [hx]
  let v := (‖x‖:ℂ)⁻¹ • x
  have hn := norm_ne_zero_iff.mpr hx
  have hv : ‖v‖ = 1 := by
    dsimp [v]
    rw [norm_smul,norm_inv,Complex.norm_real,norm_norm,inv_mul_cancel₀ hn]
  have he : (‖x‖:ℂ) • v = x := smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hn) _
  have hb : ‖(rankOne α - σ) v‖ ≤ distance α σ := diff_unit α hσ hv
  calc
    _ = ‖(rankOne α - σ) ((‖x‖:ℂ) • v)‖ := by rw [he]
    _ ≤ _ := by
      rw [map_smul,norm_smul,Complex.norm_real,norm_norm,mul_comm]
      exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

variable [CompleteSpace H] {κ : Type*} (b : HilbertBasis κ ℂ H)

theorem fixed_trace_gap_of_lt
    (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) (hβα : ⟪β,α⟫ = 0)
    (h0 : ∀ x, U 0 x = x) (ha : HasDerivAt (fun t => U t α) a 0)
    (hb : HasDerivAt (fun t => U t β) b' 0)
    {c : ℝ} (hc : c * (‖a‖ + ‖b'‖) < ‖⟪β,a⟫‖) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ σ ∈ recurrent b (U t),
      c < singularNorm (rankOne α - σ) / 2 := by
  filter_upwards [fixed_op_gap_of_lt hα hβ hβα h0 ha hb hc] with t ht
  intro σ hσ
  obtain ⟨hn',hf⟩ := (recurrent_iff b).mp hσ
  rw [singular_distance hα hn', mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact lt_of_lt_of_le (ht σ hf) (pure_op_le_distance hα hn')

theorem fixed_trace_gap
    (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) (hβα : ⟪β,α⟫ = 0)
    (h0 : ∀ x, U 0 x = x) (ha : HasDerivAt (fun t => U t α) a 0)
    (hb : HasDerivAt (fun t => U t β) b' 0) (hn : ⟪β,a⟫ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ σ ∈ recurrent b (U t),
      c ≤ singularNorm (rankOne α - σ) / 2 := by
  obtain ⟨c,hc,hh⟩ := fixed_op_gap hα hβ hβα h0 ha hb hn
  refine ⟨c,hc,?_⟩
  filter_upwards [hh] with t ht
  intro σ hσ
  obtain ⟨hn',hf⟩ := (recurrent_iff b).mp hσ
  rw [singular_distance hα hn', mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact (ht σ hf).trans (pure_op_le_distance hα hn')

#print axioms fixed_step_bound
#print axioms fixed_op_gap_of_lt
#print axioms fixed_op_gap
#print axioms pure_op_le_distance
#print axioms fixed_trace_gap_of_lt
#print axioms fixed_trace_gap
end Detector.Return
