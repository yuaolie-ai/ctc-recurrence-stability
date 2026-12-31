import MomentIntegral

/-! If the second moment is finite, the spectral truncations converge
in the Hilbert norm. The square of each difference is dominated by the
second-moment integrand, so no boundedness of the energy is required. -/
open Filter Topology MeasureTheory
noncomputable section
namespace Detector.Spectral
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : Model X H} {e : X → ℝ} {L : ℕ → H →L[ℂ] H} {K : H → H → Prop}
  (hL : ∀ n : ℕ, Rep M (fun z => if |e z| ≤ (n:ℝ) then (e z:ℂ) else 0) (L n))
  (hlim : ∀ x y, K x y ↔ Tendsto (fun n => L n x) atTop (𝓝 y))

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem momentCut_sub (e : X → ℝ) (n m : ℕ) (z : X) :
    ‖momentCut e n z - momentCut e m z‖^2 ≤ e z ^ 2 := by
  unfold momentCut
  split <;> split <;> simp [Complex.norm_real,Real.norm_eq_abs,sq_nonneg]

include hL in
theorem moment_cauchy {x : H} (hi : Integrable (fun z => e z ^ 2) (M.μ x)) :
    CauchySeq (fun n => L n x) := by
  let g := fun n : ℕ × ℕ => fun z => momentCut e n.1 z - momentCut e n.2 z
  have hg (n : ℕ × ℕ) : Rep M (g n) (L n.1 - L n.2) := (hL n.1).sub (hL n.2)
  have ht (z : X) : Tendsto (fun n => g n z) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n : ℕ × ℕ => momentCut e n.1 z) atTop (𝓝 (e z:ℂ)) :=
      (momentCut_limit e z).comp (show Tendsto Prod.fst (atTop : Filter (ℕ × ℕ)) atTop by
        rw [← prod_atTop_atTop_eq]; exact tendsto_fst)
    have h₂ : Tendsto (fun n : ℕ × ℕ => momentCut e n.2 z) atTop (𝓝 (e z:ℂ)) :=
      (momentCut_limit e z).comp (show Tendsto Prod.snd (atTop : Filter (ℕ × ℕ)) atTop by
        rw [← prod_atTop_atTop_eq]; exact tendsto_snd)
    simpa only [sub_self] using h₁.sub h₂
  have hd := tendsto_integral_filter_of_dominated_convergence (μ := M.μ x)
    (F := fun n z => ‖g n z‖^2) (f := fun _ => (0:ℝ))
    (l := (atTop : Filter (ℕ × ℕ))) (fun z => e z ^ 2)
    (Eventually.of_forall fun n => ((hg n).meas.norm.pow_const 2).aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact momentCut_sub e n.1 n.2 z) hi
    (Eventually.of_forall fun z => by simpa using (ht z).norm.pow 2)
  rw [integral_zero] at hd
  have hh := hd.sqrt
  rw [Real.sqrt_zero] at hh
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  refine hh.congr fun n => ?_
  rw [dist_eq_norm,← (hg n).integral_sq,Real.sqrt_sq (norm_nonneg _)]
  rfl

include hL hlim in
theorem domain_moment (hme : Measurable e) (x : H) :
    (∃ y, K x y) ↔ Integrable (fun z => e z ^ 2) (M.μ x) := by
  constructor
  · rintro ⟨y,hy⟩
    exact moment_integrable hL hlim hme hy
  intro hi
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete (moment_cauchy hL hi)
  exact ⟨y,(hlim x y).mpr hy⟩

#print axioms momentCut_sub
#print axioms moment_cauchy
#print axioms domain_moment
end Detector.Spectral
