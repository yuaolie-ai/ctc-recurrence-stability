import UnboundedGap
import GenericDirections

/-!
# Generic instability from a common pair of generator-domain vectors

The action on the two resonant vectors varies continuously and real-linearly
in a normed space of perturbations. Neither continuity of the propagators in
operator norm nor differentiability in the perturbation is assumed.
-/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Instability
open Detector.Return

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {R : P → ℝ → H ≃ₗᵢ[ℂ] H} {Va Vb : P →L[ℝ] H} {T : ℝ} {a b : H} {V p₀ : P}

/-- Restriction of the strong time derivative to a ray of perturbations. -/
theorem orbit_on_ray
    (ha : ∀ p t, HasDerivAt (fun s => R p s a) (-Complex.I • R p t (Va p)) t)
    (V : P) (c t : ℝ) :
    HasDerivAt (fun s => R (c • V) s a)
      ((-Complex.I * (c : ℂ)) • R (c • V) t (Va V)) t := by
  have h := ha (c • V) t
  rw [map_smul, ← Complex.coe_smul c (Va V), map_smul, smul_smul] at h
  exact h

variable [CompleteSpace H] {κ : Type*} (basis : HilbertBasis κ ℂ H)

/-- For a fixed direction any positive number below the limiting ratio
works uniformly in the coupling and in the choice of recurrent density. -/
theorem unbounded_ray_of_lt (h0 : ∀ p x, R p 0 x = x) (hT : 0 < T)
    (hna : ‖a‖ = 1) (hnb : ‖b‖ = 1) (hba : ⟪b, a⟫ = 0)
    (ha : ∀ p t, HasDerivAt (fun s => R p s a) (-Complex.I • R p t (Va p)) t)
    (hb : ∀ p t, HasDerivAt (fun s => R p s b) (-Complex.I • R p t (Vb p)) t)
    {k : ℝ} (hk : 0 < k) (hlt : k * (‖Va V‖ + ‖Vb V‖) < ‖⟪b, Va V⟫‖) :
    ∀ᶠ c in 𝓝[≠] (0 : ℝ), ⟪b, R (c • V) T a⟫ ≠ 0 ∧
      ∀ σ ∈ recurrent basis (R (c • V) T), k < singularNorm (rankOne a - σ) / 2 := by
  have ht : Tendsto (fun c : ℝ => c) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim : Tendsto (fun c : ℝ => ‖⟪b, Va V⟫‖ - T * |c| * ‖Va V‖ * ‖Vb V‖)
      (𝓝[≠] (0 : ℝ)) (𝓝 ‖⟪b, Va V⟫‖) := by
    simpa only [Real.norm_eq_abs, abs_zero, mul_zero, zero_mul, sub_zero] using
      (tendsto_const_nhds (x := ‖⟪b, Va V⟫‖)).sub
        (((ht.norm.const_mul T).mul_const ‖Va V‖).mul_const ‖Vb V‖)
  have hne : ∀ᶠ c in 𝓝[≠] (0 : ℝ), c ≠ 0 := eventually_mem_nhdsWithin
  filter_upwards [hne, hlim.eventually (lt_mem_nhds hlt)] with c hc hbound
  have hsmall := sub_pos.mp ((mul_nonneg hk.le
    (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans_lt hbound)
  obtain ⟨hpos, hamp, hdist⟩ := unbounded_gap basis (h0 (c • V)) hT.le hna hnb hba
    (orbit_on_ray ha V c) (orbit_on_ray hb V c) (mul_pos hT (abs_pos.mpr hc)) hsmall
  refine ⟨norm_pos_iff.mp (hpos.trans_le hamp), ?_⟩
  intro σ hσ
  exact lt_of_mul_lt_mul_right (lt_of_lt_of_le hbound (hdist σ hσ))
    (add_nonneg (norm_nonneg _) (norm_nonneg _))

/-- One nonzero matrix element suffices for an open dense set of detected
directions. Both the distance bound and the coupling range may depend on V. -/
theorem unbounded_family (h0 : ∀ p x, R p 0 x = x) (hT : 0 < T)
    (hna : ‖a‖ = 1) (hnb : ‖b‖ = 1) (hba : ⟪b, a⟫ = 0)
    (ha : ∀ p t, HasDerivAt (fun s => R p s a) (-Complex.I • R p t (Va p)) t)
    (hb : ∀ p t, HasDerivAt (fun s => R p s b) (-Complex.I • R p t (Vb p)) t)
    (hw : ⟪b, Va p₀⟫ ≠ 0) :
    IsOpen {V | ⟪b, Va V⟫ ≠ 0} ∧ Dense {V | ⟪b, Va V⟫ ≠ 0} ∧
    ∀ V : P, ⟪b, Va V⟫ ≠ 0 → ∃ k : ℝ, 0 < k ∧
      ∀ᶠ c in 𝓝[≠] (0 : ℝ), ⟪b, R (c • V) T a⟫ ≠ 0 ∧
        ∀ σ ∈ recurrent basis (R (c • V) T), k ≤ singularNorm (rankOne a - σ) / 2 := by
  let L := ((innerSL ℂ b).restrictScalars ℝ).comp Va
  have h := directions_open_dense (L := L) (e := p₀) hw
  refine ⟨h.1, h.2, ?_⟩
  intro V hV
  have hpos := norm_pos_iff.mpr hV
  let k := ‖⟪b, Va V⟫‖ / (‖Va V‖ + ‖Vb V‖ + 1)
  have hk : 0 < k := div_pos hpos (by positivity)
  have he : k * (‖Va V‖ + ‖Vb V‖ + 1) = ‖⟪b, Va V⟫‖ := div_mul_cancel₀ _ (by positivity)
  have hlt : k * (‖Va V‖ + ‖Vb V‖) < ‖⟪b, Va V⟫‖ := by linarith only [he, hk]
  refine ⟨k, hk, ?_⟩
  filter_upwards [unbounded_ray_of_lt basis h0 hT hna hnb hba ha hb hk hlt] with c hc
  exact ⟨hc.1, fun σ hσ => (hc.2 σ hσ).le⟩

#print axioms orbit_on_ray
#print axioms unbounded_ray_of_lt
#print axioms unbounded_family
end Detector.Instability
