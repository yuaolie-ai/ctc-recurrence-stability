import Mathlib.Analysis.Complex.Basic

/-!
# Generic perturbation directions in a real normed parameter space

The functional may be complex-valued even though the parameters are real.
The exceptional set is the kernel of one detected transition.  A zero
first-order witness makes no assertion about higher-order transitions.
The small-coupling neighbourhood in the conclusions may depend on direction.
-/

open Filter Topology
noncomputable section
namespace Detector.Instability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {L : E →L[ℝ] ℂ} {e : E} {Bad : E → Prop}

/-- Scaling along a fixed direction tends to zero on both sides of the origin. -/
theorem ray_tendsto_zero (V : E) :
    Tendsto (fun t : ℝ => t • V) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : E)) := by
  have h : Tendsto (fun t : ℝ => t) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa only [zero_smul] using h.smul_const V

/-- Every direction is the two-sided limit of directions detected by L,
along the affine line parallel to any fixed witness e. -/
theorem eventually_line_ne (he : L e ≠ 0) (V : E) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), L (V + t • e) ≠ 0 := by
  by_cases hV : L V = 0
  · have ht : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := eventually_mem_nhdsWithin
    filter_upwards [ht] with t ht'
    rw [map_add, hV, zero_add, map_smul]
    exact smul_ne_zero ht' he
  · have hline : Tendsto (fun t : ℝ => V + t • e) (𝓝[≠] (0 : ℝ)) (𝓝 V) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := V)).add (ray_tendsto_zero e)
    exact ((L.continuous.tendsto V).comp hline).eventually_ne hV

/-- Nonzero first-order witnesses form an open dense set of directions. -/
theorem directions_open_dense (he : L e ≠ 0) :
    IsOpen {V | L V ≠ 0} ∧ Dense {V | L V ≠ 0} := by
  refine ⟨isOpen_ne_fun L.continuous continuous_const, ?_⟩
  intro V
  have hline : Tendsto (fun t : ℝ => V + t • e) (𝓝[≠] (0 : ℝ)) (𝓝 V) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := V)).add (ray_tendsto_zero e)
  exact mem_closure_of_tendsto hline (eventually_line_ne he V)

/-- Every neighbourhood of zero contains nonzero failures on any detected ray.
The failures themselves also have nonzero first-order witnesses. -/
theorem ray_failure_in_nhds (hV : L e ≠ 0)
    (hfail : ∀ᶠ t in 𝓝[≠] (0 : ℝ), Bad (t • e)) {U : Set E} (hU : U ∈ 𝓝 (0 : E)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), t • e ∈ U ∧ t • e ≠ 0 ∧ L (t • e) ≠ 0 ∧ Bad (t • e) := by
  have ht : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := eventually_mem_nhdsWithin
  have he : e ≠ 0 := fun h => hV (by rw [h, map_zero])
  filter_upwards [ht, (ray_tendsto_zero e).eventually (eventually_mem_set.mpr hU), hfail]
    with t ht' hmem hbad
  refine ⟨hmem, smul_ne_zero ht' he, ?_, hbad⟩
  rw [map_smul]
  exact smul_ne_zero ht' hV

/-- In every nonempty open set of directions there is a ray exhibiting
failure for all sufficiently weak nonzero couplings in any prescribed
neighbourhood of the unperturbed point. -/
theorem failure_in_open_directions (he : L e ≠ 0)
    (hbad : ∀ V : E, L V ≠ 0 → ∀ᶠ t in 𝓝[≠] (0 : ℝ), Bad (t • V))
    {D U : Set E} (hD : IsOpen D) (hne : D.Nonempty) (hU : U ∈ 𝓝 (0 : E)) :
    ∃ V ∈ D, L V ≠ 0 ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), t • V ∈ U ∧ t • V ≠ 0 ∧ L (t • V) ≠ 0 ∧ Bad (t • V) := by
  obtain ⟨V, hV, hL⟩ :=
    dense_iff_inter_open.mp (directions_open_dense he).2 D hD hne
  exact ⟨V, hV, hL, ray_failure_in_nhds hL (hbad V hL) hU⟩

/-- The origin is an accumulation point of failures. In particular no open
neighbourhood at the origin can preserve the property under test. -/
theorem structural_instability (he : L e ≠ 0)
    (hbad : ∀ V : E, L V ≠ 0 → ∀ᶠ t in 𝓝[≠] (0 : ℝ), Bad (t • V)) :
    AccPt (0 : E) (𝓟 {V | Bad V}) ∧ (0 : E) ∉ interior {V | ¬Bad V} := by
  have hfreq : ∃ᶠ V in 𝓝 (0 : E), V ≠ 0 ∧ Bad V := by
    rw [frequently_iff]
    intro U hU
    obtain ⟨t, hmem, hne, _, hfail⟩ := (ray_failure_in_nhds he (hbad e he) hU).exists
    exact ⟨t • e, hmem, hne, hfail⟩
  refine ⟨accPt_iff_frequently.mpr hfreq, ?_⟩
  intro hint
  obtain ⟨V, hgood, _, hfail⟩ := frequently_iff.mp hfreq (mem_interior_iff_mem_nhds.mp hint)
  exact hgood hfail

#print axioms ray_tendsto_zero
#print axioms eventually_line_ne
#print axioms directions_open_dense
#print axioms ray_failure_in_nhds
#print axioms failure_in_open_directions
#print axioms structural_instability

end Detector.Instability
