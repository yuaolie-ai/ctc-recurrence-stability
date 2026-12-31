import GeneralInstability

/-! A continuous nonzero mode cannot cancel against a nonnegative pulse
in a sufficiently short initial time interval. -/
open Filter Topology
noncomputable section
namespace Detector.Pulse

theorem window {T : ℝ} (hT : 0 < T) (f : ℝ → ℂ) (hc : Continuous f) (hf : f 0 ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ d < T ∧ ∀ χ : ℝ → ℝ, Continuous χ → (∀ t, 0 ≤ χ t) →
      (∀ t, t ∉ Set.Ioo 0 d → χ t = 0) → (∃ t, 0 < χ t) →
      (∫ t in (0:ℝ)..T, (χ t : ℂ) * f t) ≠ 0 := by
  let c := (f 0)⁻¹
  have cp : Continuous (fun t => (c * f t).re) :=
    Complex.continuous_re.comp (continuous_const.mul hc)
  have hp : 0 < (c * f 0).re := by simp [c,hf]
  have hd : ∀ᶠ t in 𝓝 (0:ℝ), 0 < (c * f t).re :=
    cp.continuousAt.eventually (lt_mem_nhds hp)
  obtain ⟨r,hr,hnear⟩ := Metric.eventually_nhds_iff.mp hd
  obtain ⟨d,hd,hb⟩ := exists_between (lt_min hr hT)
  obtain ⟨hdr,hdt⟩ := lt_min_iff.mp hb
  have pos (t : ℝ) (ht : t ∈ Set.Ioo 0 d) : 0 < (c * f t).re := by
    apply hnear
    simpa [Real.dist_eq,abs_of_pos ht.1] using ht.2.trans hdr
  refine ⟨d,hd,hdt,?_⟩
  rintro χ hχ hn hs ⟨u,hu⟩ he
  have hi : u ∈ Set.Ioo 0 d := by
    by_contra hout
    exact hu.ne' (hs u hout)
  let z := fun t => c * ((χ t : ℂ) * f t)
  have hz : Continuous z := continuous_const.mul ((Complex.continuous_ofReal.comp hχ).mul hc)
  have proj (t : ℝ) : Complex.reCLM (z t) = χ t * (c * f t).re := by
    unfold z
    rw [mul_left_comm]
    simp [Complex.mul_re]
  have hplus : 0 < ∫ t in (0:ℝ)..T, Complex.reCLM (z t) := by
    refine intervalIntegral.integral_pos hT
      (Complex.reCLM.continuous.comp hz).continuousOn ?_ ?_
    · intro t _
      rw [proj]
      by_cases ht : t ∈ Set.Ioo 0 d
      · exact mul_nonneg (hn t) (pos t ht).le
      · simp [hs t ht]
    · exact ⟨u,⟨hi.1.le,(hi.2.trans hdt).le⟩,by rw [proj]; exact mul_pos hu (pos u hi)⟩
  rw [Complex.reCLM.intervalIntegral_comp_comm (hz.intervalIntegrable _ _)] at hplus
  unfold z at hplus
  rw [intervalIntegral.integral_const_mul,he,mul_zero,map_zero] at hplus
  exact lt_irrefl _ hplus

theorem profile {d : ℝ} (hd : 0 < d) :
    ∃ χ : ℝ → ℝ, Continuous χ ∧ (∀ t, 0 ≤ χ t) ∧
      (∀ t, t ∉ Set.Ioo 0 d → χ t = 0) ∧ (∃ t, 0 < χ t) := by
  refine ⟨fun t => max t 0 * max (d-t) 0,by fun_prop,
    fun _ => mul_nonneg (le_max_right _ _) (le_max_right _ _),?_,?_⟩
  · intro t ht
    by_cases h : 0 < t
    · have hb := le_of_not_gt (fun h' => ht ⟨h,h'⟩)
      simp [max_eq_right (sub_nonpos.mpr hb)]
    · simp [max_eq_right (le_of_not_gt h)]
  · obtain ⟨t,ht,hb⟩ := exists_between hd
    exact ⟨t,mul_pos (lt_max_of_lt_left ht) (lt_max_of_lt_left (sub_pos.mpr hb))⟩

#print axioms window
#print axioms profile
end Detector.Pulse
