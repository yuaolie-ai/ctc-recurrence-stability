import WaveSlice

/-! Spatial Fourier transform of the two Kirchhoff operators.
The continuous integrand is supported almost everywhere in a bounded
cylinder times the unit sphere. This justifies exchanging the integrals. -/
open Filter Topology MeasureTheory
noncomputable section
namespace Detector.Shell

private abbrev kMeasure : Measure (ℝ × Space) := (volume.restrict (Set.Ioi 0)).prod area

private def kPhase (v k : Space) := Complex.exp
  (((-2 * Real.pi * inner (𝕜 := ℝ) v k : ℝ) : ℂ) * Complex.I)

private def kTerm (f : Test) (t d : ℝ) (k v : Space) (p : ℝ × Space) : ℂ :=
  (p.1 : ℂ) * (kPhase v k * f (event t v + event (d*p.1) (p.1 • p.2)))

private theorem kTerm_int {o : ST} {r d : ℝ} {f : Test} (hf : InDiamond o r f)
    (hd : |d| = 1) (t : ℝ) (k : Space) :
    Integrable (Function.uncurry (kTerm f t d k)) (volume.prod kMeasure) := by
  let R := r + |t-o 0|
  let B := Metric.closedBall (spatial o) R ×ˢ
    (Set.Icc 0 R ×ˢ Metric.sphere (0 : Space) 1)
  have hc : IsCompact B := (isCompact_closedBall _ _).prod
    (isCompact_Icc.prod (isCompact_sphere _ _))
  have ht : Continuous (Function.uncurry (kTerm f t d k)) := by
    unfold Function.uncurry kTerm kPhase
    refine Continuous.mul (by fun_prop) (Continuous.mul (by fun_prop) (f.continuous.comp ?_))
    exact (event_continuous continuous_const continuous_fst).add
      (event_continuous (continuous_const.mul continuous_snd.fst)
        (continuous_snd.fst.smul continuous_snd.snd))
  unfold kMeasure
  refine ((ht.continuousOn.integrableOn_compact hc).integrable_indicator hc.measurableSet).congr ?_
  have hu : ∀ᵐ z : Space × ℝ × Space ∂volume.prod ((volume.restrict (Set.Ioi 0)).prod area),
      ‖z.2.2‖ = 1 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae area_support)
  have hs : ∀ᵐ z : Space × ℝ × Space ∂volume.prod ((volume.restrict (Set.Ioi 0)).prod area),
      0 < z.2.1 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioi))
  filter_upwards [hu,hs] with ⟨v,s,u⟩ hu hs
  change ‖u‖ = 1 at hu
  change 0 < s at hs
  by_cases hB : (v,s,u) ∈ B
  · exact Set.indicator_of_mem hB _
  rw [Set.indicator_of_not_mem hB]
  symm
  apply mul_eq_zero_of_right
  apply mul_eq_zero_of_right
  by_contra hn
  have hm := hf _ hn
  have hv : spatial (event t v + event (d*s) (s • u)) = v + s • u := by
    ext i
    change (event t v + event (d*s) (s • u)) i.succ = (v + s • u) i
    rw [PiLp.add_apply,event_next,event_next,PiLp.add_apply]
  rw [PiLp.add_apply,event_zero,event_zero,hv] at hm
  have hb := abs_sub_le (t + d*s) (o 0) t
  rw [add_sub_cancel_left,abs_mul,hd,one_mul,abs_of_pos hs,abs_sub_comm (o 0)] at hb
  have hn' := norm_sub_le (v+s • u-spatial o) (s • u)
  rw [show v+s • u-spatial o-s • u = v-spatial o by abel,norm_smul,hu,
    mul_one,Real.norm_eq_abs,abs_of_pos hs] at hn'
  apply hB
  refine ⟨?_,⟨hs.le,?_⟩,mem_sphere_zero_iff_norm.mpr hu⟩
  · change v ∈ Metric.closedBall (spatial o) (r + |t-o 0|)
    rw [Metric.mem_closedBall,dist_eq_norm]
    linarith
  · change s ≤ r + |t-o 0|
    linarith [norm_nonneg (v+s • u-spatial o)]

private theorem kTerm_shift (f : Test) (t d : ℝ) (k : Space) (s : ℝ) (u : Space) :
    (∫ v : Space, kTerm f t d k v (s,u)) =
      (s : ℂ) * (Complex.exp (((2*Real.pi*inner (𝕜 := ℝ) (s • u) k : ℝ):ℂ) * Complex.I) *
       spatialFT f (t+d*s) k) := by
  rw [← integral_sub_right_eq_self (fun v => kTerm f t d k v (s,u)) (s • u),
    spatialFT, Real.fourierIntegral_eq',← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have hev : event t (v - s • u) + event (d*s) (s • u) = event (t+d*s) v := by
    ext i
    cases i using Fin.cases with
    | zero => rw [PiLp.add_apply,event_zero,event_zero,event_zero]
    | succ i =>
      rw [PiLp.add_apply,event_next,event_next,event_next,PiLp.sub_apply,sub_add_cancel]
  simp only [kTerm,kPhase,smul_eq_mul,hev,← mul_assoc,← Complex.exp_add,inner_sub_left]
  push_cast
  ring_nf

theorem kirchhoff_transform (ha : AngularSine) {o : ST} {r d : ℝ} {f : Test}
    (hf : InDiamond o r f) (hd : |d| = 1) (t : ℝ) (k : Space) (hk : k ≠ 0) :
    Real.fourierIntegral (fun v => kirchhoff d f (event t v)) k =
      ∫ s in Set.Ioi (0 : ℝ), sineKernel k s * spatialFT f (t+d*s) k := by
  let F := Function.uncurry (kTerm f t d k)
  have hi : Integrable F (volume.prod kMeasure) := kTerm_int hf hd t k
  let c := (((4 * Real.pi : ℝ) : ℂ))⁻¹
  calc
    _ = c * ∫ z, F z ∂volume.prod kMeasure := by
      rw [Real.fourierIntegral_eq',integral_prod _ hi,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hi.prod_right_ae] with v hv
      rw [integral_prod _ hv]
      simp only [kirchhoff,F,Function.uncurry,kTerm,integral_const_mul,smul_eq_mul,kPhase,c]
      rw [mul_left_comm]
      congr 1
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun s => mul_left_comm _ _ _)
    _ = _ := by
      rw [integral_prod_symm _ hi,integral_prod _ hi.integral_prod_right,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      simp only [F,Function.uncurry,kTerm_shift,integral_const_mul,integral_mul_const]
      rw [← mul_assoc (s : ℂ),ha s hs k hk,← mul_assoc,← mul_assoc]
      unfold c
      push_cast
      rw [inv_mul_cancel₀ (by exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr
        Real.pi_ne_zero)),one_mul]

theorem kirchhoff_transform_integrable (ha : AngularSine) {o : ST} {r d : ℝ} {f : Test}
    (hf : InDiamond o r f) (hd : |d| = 1) (t : ℝ) (k : Space) (hk : k ≠ 0) :
    IntegrableOn (fun s : ℝ => sineKernel k s * spatialFT f (t+d*s) k) (Set.Ioi 0) := by
  have hi := kTerm_int hf hd t k
  refine (hi.integral_prod_right.integral_prod_left.const_mul (4*Real.pi : ℂ)⁻¹).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  simp only [Function.uncurry,kTerm_shift,integral_const_mul,integral_mul_const]
  rw [← mul_assoc (s : ℂ),ha s hs k hk,← mul_assoc,← mul_assoc,
    inv_mul_cancel₀ (by exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr
      Real.pi_ne_zero)),one_mul]

#print axioms kirchhoff_transform
#print axioms kirchhoff_transform_integrable
end Detector.Shell
end
