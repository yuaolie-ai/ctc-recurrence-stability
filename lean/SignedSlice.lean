import AngularSine
import KirchhoffTransform

open MeasureTheory Filter Topology
noncomputable section
namespace Detector.Shell
variable {o : ST} {r : ℝ} {f : Test}


theorem event_split_preserving :
    MeasurePreserving (fun x : ST => (x 0,spatial x)) volume
      ((volume : Measure ℝ).prod (volume : Measure Space)) := by
  have hm := ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin 3)).symm).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).comp
      (EuclideanSpace.volume_preserving_measurableEquiv (Fin 4)))
  convert hm using 1

theorem event_prod (g : ST → ℂ) (hg : Continuous g) (hi : Integrable g) :
    Integrable (fun p : ℝ × Space => g (event p.1 p.2)) (volume.prod volume) ∧
    (∫ y, g y) = ∫ s : ℝ, ∫ v : Space, g (event s v) := by
  let G : ℝ × Space → ℂ := fun p => g (event p.1 p.2)
  have hc : Continuous G := hg.comp (event_continuous continuous_fst continuous_snd)
  have he : G ∘ (fun x : ST => (x 0,spatial x)) = g := by
    funext x
    simp [G,event_spatial]
  have hi' := (event_split_preserving.integrable_comp hc.aestronglyMeasurable).mp
    (he.symm ▸ hi : Integrable (G ∘ (fun x : ST => (x 0,spatial x))))
  refine ⟨hi',?_⟩
  exact (show (∫ y, g y) = ∫ p, G p ∂volume.prod volume by
    rw [← event_split_preserving.map_eq,integral_map
      event_split_preserving.measurable.aemeasurable hc.aestronglyMeasurable]
    simp only [G,event_spatial]).trans (integral_prod G hi')


def freqFactor (k : Space) : ℂ :=
  (Complex.I * ‖k‖) * (4*Real.pi : ℂ)

theorem plane_event (s a : ℝ) (v k : Space) :
    planeWave (event s v) (event a k) =
      Complex.exp (((-2*Real.pi*(s*a) : ℝ):ℂ) * Complex.I) *
      Complex.exp (((-2*Real.pi*inner (𝕜 := ℝ) v k : ℝ):ℂ) * Complex.I) := by
  rw [planeWave,event_inner,← Complex.exp_add]
  push_cast
  ring_nf

theorem phase_sine (k : Space) (hk : k ≠ 0) (s : ℝ) :
    Complex.exp (((-2*Real.pi*(s*(-‖k‖)) : ℝ):ℂ) * Complex.I) -
    Complex.exp (((-2*Real.pi*(s*‖k‖) : ℝ):ℂ) * Complex.I) =
    freqFactor k * sineKernel k s := by
  have hw : (2*Real.pi*‖k‖ : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk))
  rw [sineKernel,Complex.ofReal_sin,Complex.sin,freqFactor]
  rw [show -2*Real.pi*(s*(-‖k‖)) = 2*Real.pi*‖k‖*s by ring,
    show -2*Real.pi*(s*‖k‖) = -(2*Real.pi*‖k‖*s) by ring, Complex.ofReal_neg]
  set a := Complex.exp _
  field_simp
  ring_nf
  simp [Complex.I_sq, sub_eq_add_neg]

def planeGap (f : Test) (t : ℝ) (k : Space) (y : ST) : ℂ :=
  planeWave (y - event t 0) (event (-‖k‖) k) * f y -
    planeWave (y - event t 0) (event ‖k‖ k) * f y

theorem planeGap_slice (f : Test) (t : ℝ) (k : Space) (hk : k ≠ 0) (s : ℝ) :
    (∫ v : Space, planeGap f t k (event (t+s) v)) =
      freqFactor k * (sineKernel k s * spatialFT f (t+s) k) := by
  rw [spatialFT,Real.fourierIntegral_eq',← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have he : event (t+s) v - event t 0 = event s v := by
    ext i
    cases i using Fin.cases with
    | zero => simp [event_zero]
    | succ j => simp [event_next]
  dsimp only
  rw [planeGap,he,plane_event,plane_event,← sub_mul,← sub_mul,phase_sine k hk,smul_eq_mul]
  ring

theorem planeGap_integral (f : Test) (t : ℝ) (k : Space) (hk : k ≠ 0) :
    (∫ y, planeGap f t k y) = freqFactor k *
      ((∫ s in Set.Ioi (0:ℝ), sineKernel k s * spatialFT f (t+1*s) k) -
       (∫ s in Set.Ioi (0:ℝ), sineKernel k s * spatialFT f (t+(-1)*s) k)) := by
  have hg : Continuous (planeGap f t k) := by
    unfold planeGap planeWave
    fun_prop
  have hi : Integrable (planeGap f t k) :=
    (plane_integrable f _ _).sub (plane_integrable f _ _)
  have hp := event_prod _ hg hi
  let g := fun s => ∫ v : Space, planeGap f t k (event (t+s) v)
  have hint : Integrable g := hp.1.integral_prod_left.comp_add_left t
  have he : (∫ y, planeGap f t k y) = ∫ s, g s :=
    hp.2.trans (integral_add_left_eq_self _ t).symm
  rw [he,← integral_add_compl measurableSet_Ioi hint,Set.compl_Ioi,
    ← neg_zero (G := ℝ),← integral_comp_neg_Ioi,neg_zero]
  simp only [g,planeGap_slice f t k hk,sineKernel, mul_neg,Real.sin_neg,Complex.ofReal_neg,
    neg_div,neg_mul, integral_const_mul, mul_neg,integral_neg, one_mul]
  ring


def KernelTransform : Prop :=
  ∀ {o : ST} {r d : ℝ} {f : Test}, InDiamond o r f → |d| = 1 →
    ∀ (t : ℝ) (k : Space), k ≠ 0 →
      Real.fourierIntegral (fun v => kirchhoff d f (event t v)) k =
        ∫ s in Set.Ioi (0:ℝ), sineKernel k s * spatialFT f (t+d*s) k

theorem kirchhoff_slice_reg {d : ℝ} (hf : InDiamond o r f) (hd : |d| = 1) (t : ℝ) :
    Continuous (fun v => kirchhoff d f (event t v)) ∧
    Integrable (fun v => kirchhoff d f (event t v)) := by
  have hc : Continuous (fun v => kirchhoff d f (event t v)) :=
    (kirchhoff_smooth hf hd).continuous.comp (event_continuous continuous_const continuous_id)
  refine ⟨hc,hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (spatial o) (r + |t-o 0|)) ?_)⟩
  intro v hv
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact le_of_not_gt fun h => hv (kirchhoff_spatial hf hd t v h.le)

theorem spatial_sub {F G : Space → ℂ} (hF : Integrable F) (hG : Integrable G)
    (c : ℂ) (k : Space) :
    Real.fourierIntegral (fun v => c * (F v - G v)) k =
      c * (Real.fourierIntegral F k - Real.fourierIntegral G k) := by
  let e := fun v => Complex.exp (((-2*Real.pi*inner (𝕜 := ℝ) v k : ℝ):ℂ)*Complex.I)
  have hint (f : Space → ℂ) (hi : Integrable f) : Integrable (fun v => e v • f v) := by
    refine hi.norm.mono' ((show Continuous e by unfold e; fun_prop).aestronglyMeasurable.smul
      hi.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun v => by simp [e,norm_smul,Complex.norm_exp,Complex.mul_re]
  rw [Real.fourierIntegral_eq',Real.fourierIntegral_eq',Real.fourierIntegral_eq',
    ← integral_sub (hint F hF) (hint G hG),← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun v => ?_
  dsimp only [e,smul_eq_mul]
  ring

theorem slice_from_transform (ht : KernelTransform) (o : ST) (r : ℝ) :
    SliceFormula o r := by
  intro f t k hk
  change Real.fourierIntegral (fun v => ((4*Real.pi : ℝ):ℂ) *
    (kirchhoff 1 f.val (event t v) - kirchhoff (-1) f.val (event t v))) k =
    (∫ y, planeGap f.val t k y) / (Complex.I * ‖k‖)
  have hp := kirchhoff_slice_reg (d := 1) f.property.1 (by norm_num) t
  have hm := kirchhoff_slice_reg (d := -1) f.property.1 (by norm_num) t
  rw [spatial_sub hp.2 hm.2,ht f.property.1 (by norm_num) t k hk,
    ht f.property.1 (by norm_num) t k hk,planeGap_integral f.val t k hk,freqFactor]
  rw [eq_div_iff (mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)))]
  push_cast
  ring


/-- The full signed formula, with the spatial Fourier and time-translation
    normalizations fixed by the four-dimensional Fourier integral. -/
theorem slice_formula (o : ST) (r : ℝ) : SliceFormula o r :=
  slice_from_transform (fun hf hd t k hk => kirchhoff_transform angular_sine hf hd t k hk) o r

#print axioms event_split_preserving
#print axioms planeGap_integral
#print axioms kirchhoff_slice_reg
#print axioms slice_formula
end Detector.Shell
end
