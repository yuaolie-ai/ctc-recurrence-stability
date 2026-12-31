import KGBridge

open MeasureTheory Filter Topology
noncomputable section
namespace Detector.Shell

def spatialFT (f : Test) (t : ℝ) (k : Space) : ℂ :=
  Real.fourierIntegral (fun v => f (event t v)) k

def sineKernel (k : Space) (s : ℝ) : ℂ :=
  (Real.sin (2*Real.pi*‖k‖*s) : ℂ) / (2*Real.pi*‖k‖ : ℂ)

def AngularSine : Prop :=
  ∀ s : ℝ, 0 < s → ∀ k : Space, k ≠ 0 →
    (s : ℂ) * (∫ u : Space, Complex.exp (((2*Real.pi*inner (𝕜 := ℝ) (s • u) k : ℝ):ℂ)
      * Complex.I) ∂area) = (4*Real.pi : ℂ) * sineKernel k s

variable {o : ST} {r : ℝ} {f : Test}

theorem space_event (t : ℝ) (v : Space) : spatial (event t v) = v := by
  ext i
  exact event_next t v i

theorem spatial_compact (hf : InDiamond o r f) (t : ℝ) :
    HasCompactSupport (fun v => f (event t v)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (spatial o) r)
  intro v hv
  have h := hf (event t v) hv
  rw [space_event] at h
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans h.le

theorem spatial_integrable (hf : InDiamond o r f) (t : ℝ) :
    Integrable (fun v => f (event t v)) :=
  (f.continuous.comp (event_continuous continuous_const continuous_id)).integrable_of_hasCompactSupport
    (spatial_compact hf t)

theorem spatialFT_off (hf : InDiamond o r f) (t : ℝ) (k : Space)
    (ht : r ≤ |t - o 0|) : spatialFT f t k = 0 := by
  have he : (fun v => f (event t v)) = (0 : Space → ℂ) := by
    funext v
    change f (event t v) = 0
    by_contra hn
    have h := hf _ hn
    rw [event_zero] at h
    exact (not_lt_of_ge (ht.trans (le_add_of_nonneg_right (norm_nonneg _)))) h
  rw [spatialFT,he,Real.fourierIntegral_eq']
  simp

#print axioms spatial_integrable
#print axioms spatialFT_off
end Detector.Shell
end
