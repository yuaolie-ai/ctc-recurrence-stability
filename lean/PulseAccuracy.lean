import LocalDetector
import SingleInput

/-! The response of the short pulse from the preceding work is
linear in amplitude. This makes a bound on the *joint* error possible
even if the processor is asked to work on just one data vector. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Autonomy
open Detector.Pulse Detector.Programming
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (B : Probe H) (p : Gate B.T) {a b : H}

theorem response (ho : ⟪b,a⟫ = 0) (hk : ⟪b,B.K p a⟫ ≠ 0) :
    ∀ᶠ c in 𝓝[≠] (0:ℝ), ‖⟪b,B.K p a⟫‖ / 2 * |c| ≤ ‖⟪b,B.U p c a⟫‖ := by
  have h : HasDerivAt (fun c => ⟪b,B.U p c a⟫) ⟪b,(-Complex.I) • B.K p a⟫ 0 := by
    simpa only [inner_zero_left,zero_add,add_zero] using
      (hasDerivAt_const (0:ℝ) b).inner ℂ (B.derivative p a)
  have ht := h.tendsto_slope_zero.norm
  have he : ‖⟪b,(-Complex.I) • B.K p a⟫‖ = ‖⟪b,B.K p a⟫‖ := by
    simp [inner_smul_right,norm_mul]
  rw [he] at ht
  filter_upwards [ht.eventually (lt_mem_nhds
    (half_lt_self (norm_pos_iff.mpr hk))),eventually_mem_nhdsWithin] with c h₁ h₂
  change c ≠ 0 at h₂
  simp only [zero_add,B.initU,ho,sub_zero,norm_smul,norm_inv,Real.norm_eq_abs] at h₁
  rw [mul_comm]
  exact ((lt_inv_mul_iff₀ (abs_pos.mpr h₂)).mp h₁).le

theorem separation (hb : ‖b‖ = 1) (ho : ⟪b,a⟫ = 0) (c : ℝ) (z w : ℂ) (hw : ‖w‖ = 1) :
    ‖⟪b,B.U p c a⟫‖ ≤ ‖z • B.total p 0 a - w • B.total p c a‖ := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (B.G B.T b)
    (z • B.total p 0 a - w • B.total p c a)
  change ‖⟪B.G B.T b, (z • (B.G B.T (B.U p 0 a)) - w • (B.G B.T (B.U p c a)))⟫‖ ≤ _ at h
  rw [inner_sub_right,inner_smul_right,inner_smul_right,
    (B.G B.T).inner_map_map,(B.G B.T).inner_map_map,B.initU,ho,mul_zero,zero_sub,
    norm_neg,norm_mul,hw,one_mul,LinearIsometryEquiv.norm_map,hb,one_mul] at h
  exact h

/-- Scalar version of the error bound. -/
private theorem scale {r d D E s k L : ℝ}
    (hr : 1/2 ≤ r) (hd : d ≤ L*s) (hE : 0 ≤ E) (hs : 0 < s)
    (hk : 0 < k) (hL : 0 ≤ L) (hsig : k*s ≤ D)
    (h : r*D^2 ≤ E*(2*d + E)) :
    min 1 (k^2/(2*(2*L+1))) * s ≤ E := by
  rcases le_total s E with hse|hes
  · exact (mul_le_of_le_one_left hs.le (min_le_left _ _)).trans hse
  have h₂ : 1/2 * (k*s)^2 ≤ E * ((2*L+1)*s) :=
    (mul_le_mul hr (pow_le_pow_left₀ (mul_nonneg hk.le hs.le) hsig 2)
      (sq_nonneg _) (by linarith)).trans
      (h.trans (mul_le_mul_of_nonneg_left (by linarith) hE))
  apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le)
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 2*(2*L+1))).mpr
  apply le_of_mul_le_mul_right _ hs
  nlinarith only [h₂]

variable {C K : Type*}
  [NormedAddCommGroup C] [InnerProductSpace ℂ C]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- For any one fixed short pulse and any finite allowed rate of
change L of the program state, first-order response forces first-order
error in the ideal nondisturbing joint output. -/
theorem error_floor (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ho : ⟪b,a⟫ = 0)
    (hk : ⟪b,B.K p a⟫ ≠ 0) {L : ℝ} (hL : 0 ≤ L) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ c in 𝓝[≠] (0:ℝ),
      ∀ (P : Processor C H K) (S : C ≃ₗᵢ[ℂ] C) (u v : C) (r : ℝ) (z w : ℂ),
      ‖u‖ = 1 → ‖v‖ = 1 → ⟪u,v⟫ = (r:ℂ) → 1/2 ≤ r → ‖u-v‖ ≤ L*|c| →
      ‖z‖ = 1 → ‖w‖ = 1 →
      m*|c| ≤ P.errors S u v a (z • B.total p 0 a) (w • B.total p c a) := by
  let k := ‖⟪b,B.K p a⟫‖ / 2
  have hkp : 0 < k := half_pos (norm_pos_iff.mpr hk)
  refine ⟨min 1 (k^2/(2*(2*L+1))), by positivity,?_⟩
  filter_upwards [response B p ho hk,eventually_mem_nhdsWithin] with c hc hne
  intro P S u v r z w hu hv huv hr hd hz hw
  have hx : ‖z • B.total p 0 a‖ = 1 := by simp [norm_smul,hz,ha]
  have hy : ‖w • B.total p c a‖ = 1 := by simp [norm_smul,hw,ha]
  exact scale hr hd (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (abs_pos.mpr hne) hkp hL (hc.trans (separation B p hb ho c z w hw))
    (P.tradeoff S hu hv ha hx hy huv)

#print axioms response
#print axioms separation
#print axioms error_floor
end Detector.Autonomy
