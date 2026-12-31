import Detector

/-!
The equal mixture of a pair of orthonormal eigenvectors.  The estimate applies
in any complex inner product space and does not require finite dimension or
an invariant subspace for the bare state.  Probabilities refer to rank-one
tests, with the test vector allowed to have norm at most one.
-/

open scoped ComplexConjugate ComplexInnerProductSpace

noncomputable section
namespace Detector.Trial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {a b ψ : H}

/-- A sum of two dyads. This is a projection when the pair is orthonormal. -/
def projection (a b : H) : H →L[ℂ] H :=
  (innerSL ℂ a).smulRight a + (innerSL ℂ b).smulRight b

/-- Convex combination of the two pure densities with weights 1/2. -/
def mixture (a b : H) : H →L[ℂ] H :=
  ((1/2 : ℝ) : ℂ) • projection a b

theorem projection_apply (a b v : H) :
    projection a b v = ⟪a,v⟫ • a + ⟪b,v⟫ • b := rfl

theorem mixture_apply (a b v : H) :
    mixture a b v = ((1/2 : ℝ) : ℂ) • projection a b v := rfl

theorem projection_symm (a b v u : H) : ⟪projection a b v,u⟫ = ⟪v,projection a b u⟫ := by
  simp only [projection_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, inner_conj_symm, mul_comm]

theorem mixture_symm (a b v u : H) : ⟪mixture a b v,u⟫ = ⟪v,mixture a b u⟫ := by
  rw [mixture_apply, mixture_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    projection_symm]

private theorem fixed_dyad {U : H ≃ₗᵢ[ℂ] H} {z : ℂ} (hua : U a = z • a) (v : H) :
    U (⟪a,v⟫ • a) = ⟪a,U v⟫ • a := by
  by_cases ha : a = 0
  · simp [ha]
  have hz : ‖z‖ = 1 := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr ha)
    rw [one_mul, ← norm_smul, ← hua, U.norm_map]
  rw [U.map_smul, ← U.inner_map_map a v, hua, inner_smul_left, smul_smul,
    mul_right_comm, Complex.conj_mul', hz]
  simp

theorem mixture_fixed {U : H ≃ₗᵢ[ℂ] H} {z w : ℂ}
    (hua : U a = z • a) (hub : U b = w • b) (v : H) :
    U (mixture a b v) = mixture a b (U v) := by
  rw [mixture_apply, mixture_apply, U.map_smul, projection_apply, projection_apply,
    map_add, fixed_dyad hua, fixed_dyad hub]

theorem projection_sq (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0) (v : H) :
    ‖projection a b v‖^2 = ‖⟪a,v⟫‖^2 + ‖⟪b,v⟫‖^2 := by
  have hor : ⟪⟪a,v⟫ • a, ⟪b,v⟫ • b⟫ = 0 := by
    rw [inner_smul_left, inner_smul_right, hab, mul_zero, mul_zero]
  rw [projection_apply, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hor,
    norm_smul, norm_smul, ha, hb, mul_one, mul_one, sq, sq]

theorem projection_idem (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0) (v : H) :
    projection a b (projection a b v) = projection a b v := by
  have hba : ⟪b,a⟫ = 0 := by rw [← inner_conj_symm, hab, map_zero]
  simp [projection_apply, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
    ha, hb, hab, hba]

theorem projection_orthogonal (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0) (v u : H) :
    ⟪projection a b v,u - projection a b u⟫ = 0 := by
  rw [projection_symm, map_sub, projection_idem ha hb hab, sub_self, inner_zero_right]

theorem pythagoras (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0) (v : H) :
    ‖projection a b v‖^2 + ‖v - projection a b v‖^2 = ‖v‖^2 := by
  rw [sq, sq, ← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (projection_orthogonal ha hb hab v v), add_sub_cancel, sq]

theorem residual_sq (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0) (hψ : ‖ψ‖ = 1) :
    ‖ψ - projection a b ψ‖^2 = 1 - ‖⟪a,ψ⟫‖^2 - ‖⟪b,ψ⟫‖^2 := by
  have h := pythagoras ha hb hab ψ
  rw [hψ, projection_sq ha hb hab] at h
  linarith

theorem mixture_probability (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0) (v : H) :
    (⟪v,mixture a b v⟫).re = 1/2 * ‖projection a b v‖^2 := by
  have hs : ⟪v,projection a b v⟫ = ⟪projection a b v,projection a b v⟫ := by
    rw [projection_symm a b v (projection a b v), projection_idem ha hb hab]
  rw [mixture_apply, inner_smul_right, hs, Complex.re_ofReal_mul]
  exact congrArg (fun x : ℝ => 1/2*x) (inner_self_eq_norm_sq (𝕜 := ℂ) _)

theorem mixture_bounds (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0)
    (v : H) (hv : ‖v‖ ≤ 1) :
    0 ≤ (⟪v,mixture a b v⟫).re ∧ (⟪v,mixture a b v⟫).re ≤ 1 := by
  rw [mixture_probability ha hb hab]
  constructor
  · positivity
  · linarith [pythagoras ha hb hab v, sq_nonneg ‖v - projection a b v‖,
      pow_le_pow_left₀ (norm_nonneg v) hv 2]

/-- The real weighted Cauchy estimate.  Here r,d and s,t are the lengths of the
projected and complementary components of the input and the test vector. -/
private theorem weighted_bound {r d s t l : ℝ}
    (h1 : r^2 + d^2 = 1) (h2 : s^2 + t^2 ≤ 1)
    (hl : 0 ≤ l) (hl' : l ≤ r*s + d*t) :
    |l^2 - 1/2 * s^2| ≤ 1/2 + d^2 := by
  have hcs : (r*s + d*t)^2 ≤ (r^2 + 2*d^2)*(s^2 + t^2/2) := by
    linarith [sq_nonneg (r*t - 2*d*s)]
  have hrt : r^2 + 2*d^2 = 1 + d^2 := by linarith
  have hst : s^2 + t^2/2 ≤ 1 := by linarith [sq_nonneg t]
  rw [hrt, add_mul, one_mul] at hcs
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [sq_nonneg l, sq_nonneg t, sq_nonneg d]
  · linarith [pow_le_pow_left₀ hl hl' 2,
      mul_le_mul_of_nonneg_left hst (sq_nonneg d)]

/-- Dimension-independent upper bound, with unit coefficient on the
squared residual.  No approximation to the propagation law is used. -/
theorem upper_bound (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0)
    (hψ : ‖ψ‖ = 1) (v : H) (hv : ‖v‖ ≤ 1) :
    |‖⟪ψ,v⟫‖^2 - (⟪v,mixture a b v⟫).re| ≤ 1/2 + ‖ψ - projection a b ψ‖^2 := by
  let Q := projection a b
  have hsplit : ⟪ψ,v⟫ = ⟪Q ψ,Q v⟫ + ⟪ψ - Q ψ,v - Q v⟫ := by
    rw [inner_sub_left, projection_orthogonal ha hb hab, sub_zero, projection_symm,
      projection_idem ha hb hab, inner_sub_right, add_sub_cancel]
  have hnorm : ‖⟪ψ,v⟫‖ ≤ ‖Q ψ‖*‖Q v‖ + ‖ψ-Q ψ‖*‖v-Q v‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add
      (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
  rw [mixture_probability ha hb hab]
  apply weighted_bound _ _ (norm_nonneg _) hnorm
  · rw [pythagoras ha hb hab, hψ, one_pow]
  · rw [pythagoras ha hb hab]
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg v) hv 2

#print axioms mixture_symm
#print axioms mixture_fixed
#print axioms residual_sq
#print axioms mixture_probability
#print axioms mixture_bounds
#print axioms upper_bound

end Detector.Trial
