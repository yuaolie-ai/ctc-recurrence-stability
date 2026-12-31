import MeasureModel

/-! Indicators of open sets are bounded pointwise limits of continuous
ramps. Each countable union is an increasing limit of finite unions. -/
open Filter Topology MeasureTheory
noncomputable section
namespace Detector.Spectral
variable {X : Type} [MetricSpace X]

theorem indicator_ramps (s : Set X) (hs : IsOpen s) :
    ∃ g : ℕ → C(X,ℂ), (∀ n z, ‖g n z‖ ≤ 1) ∧
      ∀ z, Tendsto (fun n => g n z) atTop (𝓝 (s.indicator (fun _ => (1:ℂ)) z)) := by
  by_cases hc : sᶜ.Nonempty
  · let g : ℕ → C(X,ℂ) := fun n =>
      ⟨fun z => ((min 1 ((n:ℝ) * Metric.infDist z sᶜ):ℝ):ℂ),
       Complex.continuous_ofReal.comp
        (continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt _)))⟩
    refine ⟨g,?_,?_⟩
    · intro n z
      have hn : 0 ≤ min 1 ((n:ℝ) * Metric.infDist z sᶜ) :=
        le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg)
      change ‖((min 1 ((n:ℝ) * Metric.infDist z sᶜ):ℝ):ℂ)‖ ≤ 1
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
      exact min_le_left _ _
    · intro z
      by_cases hz : z ∈ s
      · have hp : 0 < Metric.infDist z sᶜ := lt_of_le_of_ne Metric.infDist_nonneg
          (Ne.symm fun h => ((hs.isClosed_compl.mem_iff_infDist_zero hc).mpr h) hz)
        obtain ⟨N,hN⟩ := exists_nat_gt (1 / Metric.infDist z sᶜ)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have h : 1 ≤ (n:ℝ)*Metric.infDist z sᶜ :=
          (div_le_iff₀ hp).mp (hN.le.trans (Nat.cast_le.mpr hn))
        simp only [Set.indicator_of_mem hz,g,ContinuousMap.coe_mk,min_eq_left h,
          Complex.ofReal_one]
      · have he := Metric.infDist_zero_of_mem (show z ∈ sᶜ from hz)
        refine tendsto_const_nhds.congr (fun n => ?_)
        simp [g,Set.indicator,hz,he]
  · have hu : s = Set.univ := by
      ext z
      exact iff_of_true (by by_contra h; exact hc ⟨z,h⟩) (Set.mem_univ _)
    subst s
    exact ⟨fun _ => 1,by simp,fun _ => by simp⟩

def initialUnion (s : ℕ → Set X) (n : ℕ) := {x | ∃ i < n, x ∈ s i}

omit [MetricSpace X] in
theorem initialUnion_succ (s : ℕ → Set X) (n : ℕ) :
    initialUnion s (n+1) = initialUnion s n ∪ s n := by
  ext z
  constructor
  · rintro ⟨i,hi,hz⟩
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|h
    · exact Or.inr hz
    · exact Or.inl ⟨i,h,hz⟩
  · rintro (⟨i,hi,hz⟩|h)
    · exact ⟨i,by omega,hz⟩
    · exact ⟨n,by omega,h⟩

omit [MetricSpace X] in
theorem initialUnion_limit (s : ℕ → Set X) (z : X) :
    Tendsto (fun n => (initialUnion s n).indicator (fun _ => (1:ℂ)) z) atTop
      (𝓝 ((⋃ n, s n).indicator (fun _ => (1:ℂ)) z)) := by
  refine tendsto_const_nhds.congr' ?_
  by_cases h : z ∈ ⋃ n, s n
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    filter_upwards [eventually_gt_atTop i] with n hn
    have he : z ∈ initialUnion s n := ⟨i,hn,hi⟩
    rw [Set.indicator_of_mem h,Set.indicator_of_mem he]
  · refine Eventually.of_forall fun n => ?_
    have he : z ∉ initialUnion s n := by
      rintro ⟨i,_,hi⟩
      exact h (Set.mem_iUnion.mpr ⟨i,hi⟩)
    simp [Set.indicator,h,he]

#print axioms indicator_ramps
#print axioms initialUnion_succ
#print axioms initialUnion_limit
end Detector.Spectral
