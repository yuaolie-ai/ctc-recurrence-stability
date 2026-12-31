import SpatialDeriv
import SignedSlice

/-! The retarded inverse on real diamond tests. The identity is first
    verified on every nonzero spatial frequency by a boundary evaluation.
    Fourier inversion of the difference then gives pointwise equality. -/

open MeasureTheory Filter Topology
noncomputable section
namespace Detector.Shell
variable {o : ST} {r : ℝ} {f : Test}


theorem sineKernel_deriv {k : Space} (hk : k ≠ 0) (s : ℝ) :
    HasDerivAt (sineKernel k) (Real.cos (2*Real.pi*‖k‖*s) : ℂ) s := by
  let w := 2*Real.pi*‖k‖
  have hw : w ≠ 0 := by unfold w; positivity
  have hd := (((hasDerivAt_id' s).const_mul w).sin.ofReal_comp).div_const (w : ℂ)
  rw [mul_one, Complex.ofReal_mul (Real.cos (w * s)) w, mul_div_cancel_right₀ _
    (Complex.ofReal_ne_zero.mpr hw)] at hd
  simpa only [w,Complex.ofReal_mul,Complex.ofReal_ofNat] using hd

theorem sineKernel_first_integral (k : Space) (hk : k ≠ 0)
    (a b c : ℝ → ℂ)
    (ha : ∀ s, HasDerivAt a (-b s) s)
    (hb : ∀ s, HasDerivAt b (-c s) s) (s : ℝ) :
    HasDerivAt
      (fun z => -sineKernel k z * b z - (Real.cos (2*Real.pi*‖k‖*z) : ℂ) * a z)
      (sineKernel k s * (c s + (2*Real.pi*‖k‖ : ℂ)^2 * a s)) s := by
  have hd := (((hasDerivAt_id' s).const_mul (2*Real.pi*‖k‖)).cos.ofReal_comp)
  convert (((sineKernel_deriv hk s).neg.mul (hb s)).sub (hd.mul (ha s))) using 1
  rw [sineKernel]
  have h : (2*Real.pi*‖k‖ : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk))
  simp only [mul_one,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_ofNat]
  field_simp
  ring


theorem retarded_deriv (hf : InDiamond o r f) (t : ℝ) (k : Space) (s : ℝ) :
    HasDerivAt (fun y => spatialFT f (t-y) k) (-spatialFT (derivAt 0 f) (t-s) k) s := by
  simpa [Function.comp_def] using
    (spatialFT_time hf (t-s) k).scomp s ((hasDerivAt_id' s).const_sub t)

theorem retarded_frequency (f : testD o r) (t : ℝ) (k : Space) (hk : k ≠ 0) :
    Real.fourierIntegral (fun v => retarded (kg f.val) (event t v)) k =
      spatialFT f.val t k := by
  have hkg : InDiamond o r (kg f.val) := (kg_local f.property).1
  have hd : |(-1 : ℝ)| = 1 := by norm_num
  rw [retarded,kirchhoff_transform angular_sine hkg hd t k hk]
  let a := fun s => spatialFT f.val (t-s) k
  let b := fun s => spatialFT (derivAt 0 f.val) (t-s) k
  let c := fun s => spatialFT (derivAt 0 (derivAt 0 f.val)) (t-s) k
  let G := fun s => -sineKernel k s * b s - (Real.cos (2*Real.pi*‖k‖*s) : ℂ) * a s
  have hp : ∀ s : ℝ, HasDerivAt G
      (sineKernel k s * spatialFT (kg f.val) (t + -1*s) k) s := by
    intro s
    rw [neg_one_mul,← sub_eq_add_neg,spatialFT_kg f.property.1]
    exact sineKernel_first_integral k hk a b c (retarded_deriv f.property.1 t k)
      (retarded_deriv (deriv_diamond 0 f.property.1) t k) s
  have hz : Tendsto G atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (r+t-o 0)] with s hs
    have he : r ≤ |t-s-o 0| := by linarith [neg_le_abs (t-s-o 0)]
    simp only [G,a,b,spatialFT_off f.property.1 _ _ he,
      spatialFT_off (deriv_diamond 0 f.property.1) _ _ he,mul_zero,sub_zero]
  have hi := kirchhoff_transform_integrable angular_sine hkg hd t k hk
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ => hp s) hi hz]
  simp [G,a,sineKernel]

/-- Invert the difference. Equality away from the singleton {0} suffices,
    and the vanishing Fourier transform is automatically integrable. -/
theorem spatial_unique {a b : Space → ℂ} (ha : Continuous a) (hb : Continuous b)
    (hi : Integrable a) (hj : Integrable b)
    (he : ∀ k, k ≠ 0 → Real.fourierIntegral a k = Real.fourierIntegral b k) :
    a = b := by
  have hn : ∀ᵐ k : Space, k ≠ 0 := by rw [ae_iff]; simp
  have hz : Real.fourierIntegral (a-b) =ᵐ[volume] (0 : Space → ℂ) := by
    filter_upwards [hn] with k hk
    have h := spatial_sub hi hj 1 k
    simp only [one_mul,he k hk,sub_self] at h
    exact h
  have hd := (ha.sub hb).fourier_inversion (hi.sub hj) ((integrable_zero _ _ _).congr hz.symm)
  change Real.fourierIntegralInv (Real.fourierIntegral (a-b)) = a-b at hd
  apply sub_eq_zero.mp
  rw [← hd]
  funext k
  apply integral_eq_zero_of_ae
  filter_upwards [hz] with v hv
  rw [hv,Pi.zero_apply,smul_zero]

theorem retarded_inverse (o : ST) (r : ℝ) : RetardedInverse o r := by
  intro f
  funext x
  have hR := kirchhoff_slice_reg (d := -1) (kg_local f.property).1 (by norm_num) (x 0)
  have he := spatial_unique hR.1
    (f.val.continuous.comp (event_continuous (continuous_const (y := x 0)) continuous_id))
    hR.2 (spatial_integrable f.property.1 (x 0)) (retarded_frequency f (x 0))
  have hx := congrFun he (spatial x)
  simpa only [Function.comp_apply,id_eq,event_spatial,retarded] using hx

#print axioms sineKernel_first_integral
#print axioms retarded_frequency
#print axioms spatial_unique
#print axioms retarded_inverse

end Detector.Shell
end
