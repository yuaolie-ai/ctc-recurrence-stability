import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import TwoLimits

/-! Local analytic inversion in the graph chart. No spectral theorem
or physical assumption is used in this module. -/
open Filter Topology
noncomputable section
namespace Detector.Branch
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

theorem solve_id {f : H → H} (hf : AnalyticAt ℂ f 0)
    (hd : HasStrictFDerivAt f (ContinuousLinearMap.id ℂ H) 0) (h0 : f 0 = 0) :
    ∃ g : H → H, AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ ∀ᶠ y in 𝓝 (0:H), f (g y) = y := by
  let e := ContinuousLinearEquiv.refl ℂ H
  have h : HasStrictFDerivAt f (e : H →L[ℂ] H) 0 := hd
  refine ⟨HasStrictFDerivAt.localInverse f e 0 h, ?_, ?_, ?_⟩
  · obtain ⟨p,hp⟩ := hf
    have h1 : p 1 = (continuousMultilinearCurryFin1 ℂ H H).symm (e : H →L[ℂ] H) :=
      (continuousMultilinearCurryFin1 ℂ H H).eq_symm_apply.mpr
        (hp.hasFDerivAt.unique h.hasFDerivAt)
    let u := h.toPartialHomeomorph f
    have hh : HasFPowerSeriesAt (u : H → H) p 0 := hp
    have hi := u.hasFPowerSeriesAt_symm h.mem_toPartialHomeomorph_source hh h1
    rw [h.localInverse_def]
    rw [show u 0 = 0 from h0] at hi
    exact ⟨_,hi⟩
  · simpa only [h0] using h.localInverse_apply_image
  · simpa only [h0] using h.eventually_right_inverse

/-- The reduced unknown z solves z − ℓ(z)Kz + c f(z) = 0.
The first component c is retained, and c f(0) is placed on the right,
so that the full derivative of the augmented map is the identity. -/
theorem implicit_zero (l : H →L[ℂ] ℂ) (K : H →L[ℂ] H)
    {f : H → H} (ha : AnalyticAt ℂ f 0) :
    ∃ z : ℂ → H, AnalyticAt ℂ z 0 ∧ z 0 = 0 ∧
    ∀ᶠ c in 𝓝 (0:ℂ), z c - l (z c) • K (z c) + c • f (z c) = 0 := by
  let L := ContinuousLinearMap.fst ℂ ℂ H
  let R := ContinuousLinearMap.snd ℂ ℂ H
  let g : ℂ × H → ℂ × H := fun p =>
    (L p,R p - l (R p) • K (R p) + L p • (f (R p) - f 0))
  have hr := R.analyticAt 0
  have hl := L.analyticAt 0
  have hfr : AnalyticAt ℂ f (R 0) := by rw [map_zero]; exact ha
  have hg : AnalyticAt ℂ g 0 := hl.prod
    ((hr.sub (((l.analyticAt _).comp hr).smul ((K.analyticAt _).comp hr))).add
      (hl.smul ((hfr.comp hr).sub analyticAt_const)))
  have hD : HasStrictFDerivAt g (ContinuousLinearMap.id ℂ _) 0 := by
    have r := R.hasStrictFDerivAt (x := (0:ℂ × H))
    have t := L.hasStrictFDerivAt (x := (0:ℂ × H))
    have ha1 := (l.hasStrictFDerivAt.comp 0 r).smul (K.hasStrictFDerivAt.comp 0 r)
    have ha2 := t.smul ((hfr.hasStrictFDerivAt.comp 0 r).sub
      (hasStrictFDerivAt_const (𝕜 := ℂ) (f 0) 0))
    convert t.prodMk ((r.sub ha1).add ha2) using 1
    ext p <;> simp [L,R]
  obtain ⟨u,hu,h0,hgu⟩ := solve_id hg hD (by simp [g])
  let t : ℂ → ℂ × H := fun c => (c, -(c • f 0))
  have ht : AnalyticAt ℂ t 0 := analyticAt_id.prod (analyticAt_id.smul analyticAt_const).neg
  have ht0 : t 0 = 0 := by simp [t]
  have hua : AnalyticAt ℂ u (t 0) := ht0.symm ▸ hu
  refine ⟨fun c => R (u (t c)), (R.analyticAt _).comp (hua.comp ht), ?_, ?_⟩
  · simp only [ht0,h0,map_zero]
  have ht' : Tendsto t (𝓝 0) (𝓝 0) := by simpa only [ht0] using ht.continuousAt.tendsto
  filter_upwards [ht'.eventually hgu] with c hc
  have h1 : L (u (t c)) = c := congrArg Prod.fst hc
  have h2 : R (u (t c)) - l (R (u (t c))) • K (R (u (t c))) +
      L (u (t c)) • (f (R (u (t c))) - f 0) = -(c • f 0) := congrArg Prod.snd hc
  rw [h1,smul_sub,← add_sub_assoc] at h2
  exact sub_eq_iff_eq_add.mp h2 |>.trans (neg_add_cancel _)

#print axioms solve_id
#print axioms implicit_zero
end Detector.Branch
