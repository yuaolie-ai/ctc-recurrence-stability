import Detector

/-!
# Orbit estimates on an unbounded generator domain

Only the two displayed orbits must have strong derivatives. In particular,
neither u nor v has to be in the domain of the generator. No operator-norm
differentiability or perturbative expansion of the propagator is required.
-/

open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Instability

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {R : ℝ → F ≃ₗᵢ[ℂ] F} {T c : ℝ} {a b u v : F}

/-- A bound for one orbit from its strong derivative. -/
theorem orbit_move (h0 : ∀ x, R 0 x = x) (hT : 0 ≤ T)
    (ha : ∀ t, HasDerivAt (fun s => R s a) ((-Complex.I * (c : ℂ)) • R t u) t) :
    ‖R T a - a‖ ≤ T * |c| * ‖u‖ := by
  have hn (t : ℝ) (_ : t ∈ Set.Icc 0 T) :
      ‖(-Complex.I * (c : ℂ)) • R t u‖ ≤ |c| * ‖u‖ := by
    simp only [norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, LinearIsometryEquiv.norm_map, le_refl]
  have hm := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => R s a) (f' := fun t => (-Complex.I * (c : ℂ)) • R t u)
    (C := |c| * ‖u‖) (fun t _ => (ha t).hasDerivWithinAt) hn
    (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT)
  simp only [h0, sub_zero, Real.norm_eq_abs, abs_of_nonneg hT] at hm
  exact hm.trans_eq (by ring)

/-- A quadratic remainder in a transition matrix element. The term with two
generator applications is avoided by placing one orbit derivative on b. -/
theorem orbit_transition (h0 : ∀ x, R 0 x = x) (hT : 0 ≤ T) (hba : ⟪b, a⟫ = 0)
    (ha : ∀ t, HasDerivAt (fun s => R s a) ((-Complex.I * (c : ℂ)) • R t u) t)
    (hb : ∀ t, HasDerivAt (fun s => R s b) ((-Complex.I * (c : ℂ)) • R t v) t) :
    ‖⟪b, R T a⟫ - ((-Complex.I * (c : ℂ)) * T * ⟪b, u⟫)‖ ≤
      (T * |c|)^2 * ‖u‖ * ‖v‖ := by
  let k := -Complex.I * (c : ℂ)
  let f (s : ℝ) := ⟪b, R s a⟫ - k * (s : ℂ) * ⟪b, u⟫
  let g (t : ℝ) := k * ⟪b - R t b, R t u⟫
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := by
      simpa using (hasDerivAt_id' t).ofReal_comp
    have h := ((hasDerivAt_const t b).inner ℂ (ha t)).sub
      ((hid.const_mul k).mul_const ⟪b, u⟫)
    simpa only [f, g, k, inner_zero_left, add_zero, inner_smul_right, mul_one,
      inner_sub_left, (R t).inner_map_map, mul_sub] using h
  have hn (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      ‖g t‖ ≤ |c| * (T * |c| * ‖v‖ * ‖u‖) := by
    have h1 : ‖b - R t b‖ ≤ T * |c| * ‖v‖ := by
      rw [norm_sub_rev]
      exact (orbit_move h0 ht.1 hb).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg c))
          (norm_nonneg _))
    rw [show g t = k * ⟪b - R t b, R t u⟫ from rfl, norm_mul,
      show ‖k‖ = |c| by simp [k]]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
      (mul_le_mul h1 (R t |>.norm_map u).le (norm_nonneg _) (by positivity))
  have hm := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := g) (C := |c| * (T * |c| * ‖v‖ * ‖u‖))
    (fun t _ => (hd t).hasDerivWithinAt) hn
    (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT)
  have hz : f 0 = 0 := by simp [f, h0, hba]
  rw [hz, sub_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hT] at hm
  exact hm.trans_eq (by ring)

#print axioms orbit_move
#print axioms orbit_transition

end Detector.Instability
