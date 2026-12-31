import WaveSlice

/-! Spatial Fourier multipliers on the slices of a compactly supported test. -/

open Filter Topology MeasureTheory
open scoped FourierTransform ContDiff RealInnerProductSpace
noncomputable section
namespace Detector.Shell

variable {o : ST} {r : ℝ} {f : Test}

private def slicePhase (k v : Space) : ℂ :=
  Complex.exp (((-2 * Real.pi * ⟪v,k⟫ : ℝ) : ℂ) * Complex.I)

private theorem slicePhase_norm (k v : Space) : ‖slicePhase k v‖ = 1 := by
  simp [slicePhase,Complex.norm_exp]

private theorem slicePhase_int (hf : InDiamond o r f) (t : ℝ) (k : Space) :
    Integrable (fun v => slicePhase k v * f (event t v)) := by
  have hc : Continuous (slicePhase k) := by unfold slicePhase; fun_prop
  exact (hc.mul (f.continuous.comp (event_continuous continuous_const continuous_id))).integrable_of_hasCompactSupport
    (spatial_compact hf t).mul_left

private theorem spatialFT_eq (g : Test) (t : ℝ) (k : Space) :
    spatialFT g t k = ∫ v, slicePhase k v * g (event t v) := by
  unfold spatialFT
  rw [Real.fourierIntegral_eq']
  rfl

private theorem timeSlice_hasDerivAt (f : Test) (v : Space) (t : ℝ) :
    HasDerivAt (fun a => f (event a v)) (derivAt 0 f (event t v)) t := by
  have he : HasDerivAt (fun a => event a v) (EuclideanSpace.single 0 1 : ST) t := by
    have hi : (fun a => event a v) =
        fun a : ℝ => a • (EuclideanSpace.single 0 1 : ST) + event 0 v := by
      funext a
      ext i
      cases i using Fin.cases with
      | zero => simp [event_zero,EuclideanSpace.single_apply]
      | succ i => simp [event_next,EuclideanSpace.single_apply]
    rw [hi]
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const
      (EuclideanSpace.single 0 1 : ST)).add_const (event 0 v)
  exact (f.differentiable (event t v)).hasFDerivAt.comp_hasDerivAt t he

/-- The time derivative passes through the spatial Fourier transform.
    Uniform domination follows from the fixed spatial projection of the diamond. -/
theorem spatialFT_time (hf : InDiamond o r f) (t : ℝ) (k : Space) :
    HasDerivAt (fun a => spatialFT f a k) (spatialFT (derivAt 0 f) t k) t := by
  let K := Metric.closedBall (spatial o) r
  let C := SchwartzMap.seminorm ℝ 0 0 (derivAt 0 f)
  have hb : Integrable (K.indicator (fun _ => C)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const.mpr (.inr (isCompact_closedBall _ _).measure_lt_top))
  have hd := deriv_diamond 0 hf
  simp only [spatialFT_eq]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun a v => slicePhase k v * f (event a v))
    (F' := fun a v => slicePhase k v * derivAt 0 f (event a v))
    zero_lt_one (Eventually.of_forall fun a => (slicePhase_int hf a k).aestronglyMeasurable)
    (slicePhase_int hf t k) (slicePhase_int hd t k).aestronglyMeasurable ?_ hb ?_).2
  · refine Eventually.of_forall fun v a _ => ?_
    rw [norm_mul,slicePhase_norm,one_mul]
    by_cases hv : v ∈ K
    · rw [Set.indicator_of_mem hv]
      exact (derivAt 0 f).norm_le_seminorm ℝ _
    · rw [Set.indicator_of_not_mem hv,norm_le_zero_iff]
      by_contra hn
      have hx := hd _ hn
      rw [space_event] at hx
      apply hv
      rw [Metric.mem_closedBall,dist_eq_norm]
      linarith [abs_nonneg (event a v 0 - o 0)]
  · exact Eventually.of_forall fun v a _ =>
      (timeSlice_hasDerivAt f v a).const_mul (slicePhase k v)

#print axioms spatialFT_time

private def sliceIncl : Space →L[ℝ] ST :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => event 0 v
      map_add' := by
        intro v w
        ext i
        cases i using Fin.cases with
        | zero => simp [event_zero]
        | succ i => simp [event_next]
      map_smul' := by
        intro c v
        ext i
        cases i using Fin.cases with
        | zero => simp [event_zero]
        | succ i => simp [event_next] }

private theorem sliceIncl_single (j : Fin 3) :
    sliceIncl (EuclideanSpace.single j 1) = EuclideanSpace.single j.succ 1 := by
  change event 0 _ = _
  ext i
  cases i using Fin.cases with
  | zero => simp [event_zero,EuclideanSpace.single_apply,Ne.symm (Fin.succ_ne_zero j)]
  | succ i => simp [event_next,EuclideanSpace.single_apply]

private theorem event_spatial_eq (t : ℝ) :
    event t = fun v => sliceIncl v + event t 0 := by
  funext v
  change event t v = event 0 v + event t 0
  ext i
  cases i using Fin.cases with
  | zero => simp [event_zero]
  | succ i => simp [event_next]

/-- A spatial partial derivative has multiplier +2π i kⱼ in the negative
    exponential convention. Compact support supplies both integrability bounds. -/
theorem spatialFT_deriv (hf : InDiamond o r f) (t : ℝ) (k : Space) (j : Fin 3) :
    spatialFT (derivAt j.succ f) t k =
      (2 * (Real.pi : ℂ) * Complex.I) * (k j : ℂ) * spatialFT f t k := by
  let g := fun v => f (event t v)
  have hg : ContDiff ℝ 1 g := by
    apply (f.smooth 1).comp
    rw [event_spatial_eq]
    exact sliceIncl.contDiff.add contDiff_const
  have hi : Integrable (fderiv ℝ g) volume :=
    (hg.continuous_fderiv le_rfl).integrable_of_hasCompactSupport
      ((spatial_compact hf t).fderiv ℝ)
  have he : (fun v => derivAt j.succ f (event t v)) =
      fun v => (fderiv ℝ g v) (EuclideanSpace.single j 1) := by
    funext v
    have hv : HasFDerivAt (event t) sliceIncl v := by
      rw [event_spatial_eq]
      exact sliceIncl.hasFDerivAt.add_const _
    have hd : HasFDerivAt g _ v :=
      (f.differentiable (event t v)).hasFDerivAt.comp v hv
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, sliceIncl_single]
    rfl
  change 𝓕 (fun v => derivAt j.succ f (event t v)) k = _ * 𝓕 g k
  rw [he, ← Real.fourierIntegral_continuousLinearMap_apply hi,
    Real.fourierIntegral_fderiv (spatial_integrable hf t) (hg.differentiable le_rfl) hi,
    VectorFourier.fourierSMulRight_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.neg_apply, innerSL_apply, real_inner_comm,
    EuclideanSpace.inner_single_left, map_one, one_mul, Complex.real_smul,
    smul_eq_mul, Complex.ofReal_neg]
  ring

#print axioms spatialFT_deriv

/-- After a spatial Fourier transform, □ becomes a time oscillator with
    angular frequency 2π‖k‖. This identity includes the zero frequency. -/
theorem spatialFT_kg (hf : InDiamond o r f) (t : ℝ) (k : Space) :
    spatialFT (kg f) t k = spatialFT (derivAt 0 (derivAt 0 f)) t k +
      (2 * Real.pi * ‖k‖ : ℂ)^2 * spatialFT f t k := by
  have h (j : Fin 4) := deriv_diamond j (deriv_diamond j hf)
  let D (j : Fin 3) := derivAt j.succ (derivAt j.succ f)
  have hi : ∀ j ∈ Finset.univ,
      Integrable (fun v => slicePhase k v * D j (event t v)) :=
    fun j _ => slicePhase_int (h j.succ) t k
  have he : spatialFT (kg f) t k = spatialFT (derivAt 0 (derivAt 0 f)) t k -
      ∑ j : Fin 3, spatialFT (D j) t k := by
    have hs (x : ST) : kg f x = derivAt 0 (derivAt 0 f) x - ∑ j : Fin 3, D j x := by
      simp only [kg, Fin.sum_univ_three, SchwartzMap.sub_apply, SchwartzMap.add_apply, D]
    simp only [spatialFT_eq, hs, mul_sub, Finset.mul_sum]
    rw [integral_sub (slicePhase_int (h 0) t k) (integrable_finset_sum _ hi),
      integral_finset_sum _ hi]
  have hnorm : (‖k‖ : ℂ)^2 = ∑ j : Fin 3, (k j : ℂ)^2 := by
    have h' : ‖k‖^2 = ∑ j : Fin 3, (k j)^2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs]
    exact_mod_cast h'
  have hs (j : Fin 3) : spatialFT (D j) t k =
      (k j : ℂ)^2 * ((2 * Real.pi * Complex.I)^2 * spatialFT f t k) := by
    unfold D
    rw [spatialFT_deriv (deriv_diamond j.succ hf), spatialFT_deriv hf]
    ring
  rw [he]
  simp only [hs, ← Finset.sum_mul, ← hnorm]
  rw [mul_pow (2 * (Real.pi : ℂ)) Complex.I,Complex.I_sq]
  ring

#print axioms spatialFT_kg

end Detector.Shell
end
