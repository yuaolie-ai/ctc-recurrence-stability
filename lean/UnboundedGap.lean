import OrbitEstimate
import FixedGap

/-!
# Quantitative separation on the common generator domain

The parameter c is fixed in these estimates. No derivative with respect
to c, no bounds on the generator, and no derivatives on u or v are needed.
An overall phase has been removed so that the unperturbed generator
vanishes on the two given resonant vectors a and b.
-/
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Instability
open Detector.Return

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {R : ℝ → F ≃ₗᵢ[ℂ] F} {T c : ℝ} {a b u v : F}

/-- The reverse triangle inequality and the second-order transition remainder. -/
theorem orbit_transition_lower (h0 : ∀ x, R 0 x = x) (hT : 0 ≤ T) (hba : ⟪b, a⟫ = 0)
    (ha : ∀ t, HasDerivAt (fun s => R s a) ((-Complex.I * (c : ℂ)) • R t u) t)
    (hb : ∀ t, HasDerivAt (fun s => R s b) ((-Complex.I * (c : ℂ)) • R t v) t) :
    T * |c| * (‖⟪b, u⟫‖ - T * |c| * ‖u‖ * ‖v‖) ≤ ‖⟪b, R T a⟫‖ := by
  have h := orbit_transition h0 hT hba ha hb
  rw [norm_sub_rev] at h
  have h' := (norm_sub_norm_le _ _).trans h
  simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hT] at h'
  linarith only [h']

/-- Valid even beyond the positive lower bound range. -/
theorem orbit_commutant_bound (h0 : ∀ x, R 0 x = x) (hT : 0 ≤ T)
    (hna : ‖a‖ = 1) (hnb : ‖b‖ = 1) (hba : ⟪b, a⟫ = 0)
    (ha : ∀ t, HasDerivAt (fun s => R s a) ((-Complex.I * (c : ℂ)) • R t u) t)
    (hb : ∀ t, HasDerivAt (fun s => R s b) ((-Complex.I * (c : ℂ)) • R t v) t)
    (hτ : 0 < T * |c|) {σ : F →L[ℂ] F} (hf : ∀ w, R T (σ w) = σ (R T w)) :
    ‖⟪b, u⟫‖ - T * |c| * ‖u‖ * ‖v‖ ≤ ‖rankOne a - σ‖ * (‖u‖ + ‖v‖) := by
  have hs := fixed_step_bound (R T) σ hna hnb hba hf
  rw [inner_sub_right, hba, sub_zero] at hs
  have hm := add_le_add (orbit_move h0 hT ha) (orbit_move h0 hT hb)
  apply le_of_mul_le_mul_left _ hτ
  calc
    _ ≤ ‖⟪b, R T a⟫‖ := orbit_transition_lower h0 hT hba ha hb
    _ ≤ _ := hs
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (norm_nonneg _)
    _ = _ := by ring

/-- A positive transition, and a trace-distance obstruction uniform over
all invariant densities, in an explicit interval of punctured couplings. -/
theorem unbounded_gap [CompleteSpace F] {κ : Type*} (basis : HilbertBasis κ ℂ F)
    (h0 : ∀ x, R 0 x = x) (hT : 0 ≤ T)
    (hna : ‖a‖ = 1) (hnb : ‖b‖ = 1) (hba : ⟪b, a⟫ = 0)
    (ha : ∀ t, HasDerivAt (fun s => R s a) ((-Complex.I * (c : ℂ)) • R t u) t)
    (hb : ∀ t, HasDerivAt (fun s => R s b) ((-Complex.I * (c : ℂ)) • R t v) t)
    (hτ : 0 < T * |c|) (hsmall : T * |c| * ‖u‖ * ‖v‖ < ‖⟪b, u⟫‖) :
    0 < T * |c| * (‖⟪b, u⟫‖ - T * |c| * ‖u‖ * ‖v‖) ∧
    T * |c| * (‖⟪b, u⟫‖ - T * |c| * ‖u‖ * ‖v‖) ≤ ‖⟪b, R T a⟫‖ ∧
    ∀ σ ∈ recurrent basis (R T),
      ‖⟪b, u⟫‖ - T * |c| * ‖u‖ * ‖v‖ ≤
        singularNorm (rankOne a - σ) / 2 * (‖u‖ + ‖v‖) := by
  refine ⟨mul_pos hτ (sub_pos.mpr hsmall), orbit_transition_lower h0 hT hba ha hb, ?_⟩
  intro σ hσ
  obtain ⟨hn, hf⟩ := (recurrent_iff basis).mp hσ
  rw [singular_distance hna hn, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact (orbit_commutant_bound h0 hT hna hnb hba ha hb hτ hf).trans
    (mul_le_mul_of_nonneg_right (pure_op_le_distance hna hn)
      (add_nonneg (norm_nonneg _) (norm_nonneg _)))

#print axioms orbit_transition_lower
#print axioms orbit_commutant_bound
#print axioms unbounded_gap
end Detector.Instability
