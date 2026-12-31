import RealBranch

/-! Real-analytic normalization of a holomorphic family of Hilbert space vectors. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Branch

/-- In a neighborhood of 1 a nonnegative real function is analytic
as soon as its square is analytic and the function is continuous. -/
theorem analytic_at_unit_from_square {g : ℝ → ℝ} (hg : ContinuousAt g 0)
    (h1 : g 0 = 1) (hs : AnalyticAt ℝ (fun c => (g c)^2) 0) :
    AnalyticAt ℝ g 0 := by
  let f : ℝ → ℝ := fun x => x * x / 2
  have hf : AnalyticAt ℝ f 1 :=
    (analyticAt_id.mul analyticAt_id).div analyticAt_const (by norm_num)
  have hd : HasStrictDerivAt f 1 1 := by
    have h := ((hasStrictDerivAt_id (1:ℝ)).mul (hasStrictDerivAt_id (1:ℝ))).div_const 2
    norm_num at h
    exact h
  let e := ContinuousLinearEquiv.refl ℝ ℝ
  have hd' : HasStrictFDerivAt f (e : ℝ →L[ℝ] ℝ) 1 := by
    have hh := hd.hasStrictFDerivAt
    rwa [show (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) =
      (e : ℝ →L[ℝ] ℝ) by ext; simp [e]] at hh
  have ha : AnalyticAt ℝ (HasStrictFDerivAt.localInverse f e 1 hd') (f 1) := by
    obtain ⟨p,hp⟩ := hf
    have hp1 : p 1 = (continuousMultilinearCurryFin1 ℝ ℝ ℝ).symm (e : ℝ →L[ℝ] ℝ) :=
      (continuousMultilinearCurryFin1 ℝ ℝ ℝ).eq_symm_apply.mpr
        (hp.hasFDerivAt.unique hd'.hasFDerivAt)
    let u := hd'.toPartialHomeomorph f
    have hh : HasFPowerSeriesAt (u : ℝ → ℝ) p 1 := hp
    have hi := u.hasFPowerSeriesAt_symm hd'.mem_toPartialHomeomorph_source hh hp1
    rw [hd'.localInverse_def]
    exact ⟨_,hi⟩
  have hs' : AnalyticAt ℝ (fun c => f (g c)) 0 := by
    simp only [sq] at hs
    exact hs.div analyticAt_const (by norm_num)
  apply (ha.comp_of_eq hs' (by rw [h1])).congr
  exact (show Tendsto g (𝓝 0) (𝓝 1) by simpa only [h1] using hg.tendsto).eventually
    hd'.eventually_left_inverse



theorem unitRay_analytic {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] {X : ℂ → H}
    (ha : AnalyticAt ℂ X 0) (hn : ‖X 0‖ = 1) : AnalyticAt ℝ (unitRay X) 0 := by
  have h : AnalyticAt ℝ (fun c : ℝ => X (c:ℂ)) 0 :=
    ha.restrictScalars.comp_of_eq (Complex.ofRealCLM.analyticAt 0) (by simp)
  have hb : AnalyticAt ℝ (fun c : ℝ => ⟪X (c:ℂ), X (c:ℂ)⟫) 0 := by
    have hB : ContDiff ℝ ⊤ (fun p : H × H => ⟪p.1,p.2⟫) :=
      (isBoundedBilinearMap_inner (𝕜 := ℂ) (E := H)).contDiff
    exact hB.contDiffAt.analyticAt.comp₂ h h
  have hs : AnalyticAt ℝ (fun c : ℝ => ‖X (c:ℂ)‖^2) 0 := by
    simp_rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact (Complex.reCLM.analyticAt _).comp hb
  have hr := analytic_at_unit_from_square h.continuousAt.norm (by simp [hn]) hs
  have hc : AnalyticAt ℝ (fun c : ℝ => (‖X (c:ℂ)‖ : ℂ)) 0 :=
    (Complex.ofRealCLM.analyticAt _).comp hr
  exact (hc.inv (by simp [hn])).smul h

#print axioms analytic_at_unit_from_square
#print axioms unitRay_analytic
end Detector.Branch
