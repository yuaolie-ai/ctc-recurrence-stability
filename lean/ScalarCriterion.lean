import FixedGap

/-!
# Detecting nonscalar operators by orthogonal transitions

The pair of test vectors may vary with the operator. The proof does not
require a spin grading, a dimension bound, or even self-adjointness.
-/

open scoped ComplexInnerProductSpace
namespace Detector.General
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem normalize_vector {x : H} (hx : x ≠ 0) :
    ∃ (a : H) (r : ℂ), ‖a‖ = 1 ∧ r ≠ 0 ∧ x = r • a := by
  have hn := norm_ne_zero_iff.mpr hx
  have hr := Complex.ofReal_ne_zero.mpr hn
  refine ⟨(‖x‖ : ℂ)⁻¹ • x, (‖x‖ : ℂ), ?_, hr, (smul_inv_smul₀ hr _).symm⟩
  rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hn]

private theorem scalar_of_zero_transitions (W : H →L[ℂ] H)
    (h : ∀ a b : H, ‖a‖ = 1 → ‖b‖ = 1 → ⟪b,a⟫ = 0 → ⟪b,W a⟫ = 0) :
    ∃ z : ℂ, ∀ x, W x = z • x := by
  have hoff (x y : H) (ho : ⟪y,x⟫ = 0) : ⟪y,W x⟫ = 0 := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    obtain ⟨a,r,ha,hr,rfl⟩ := normalize_vector hx
    obtain ⟨b,s,hb,hs,rfl⟩ := normalize_vector hy
    rw [inner_smul_left, inner_smul_right] at ho
    have hab := (mul_eq_zero.mp ((mul_eq_zero.mp ho).resolve_left
      (by simpa using hs))).resolve_left hr
    rw [map_smul, inner_smul_left, inner_smul_right, h a b ha hb hab, mul_zero, mul_zero]
  have parallel (x : H) : ∃ z : ℂ, W x = z • x := by
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx]⟩
    let z := ⟪x,W x⟫ / ⟪x,x⟫
    let y := W x - z • x
    have hxx : ⟪x,x⟫ ≠ 0 := by simpa using hx
    have hxy : ⟪x,y⟫ = 0 := by
      dsimp [y, z]
      rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hxx, sub_self]
    have hyx : ⟪y,x⟫ = 0 := inner_eq_zero_symm.mp hxy
    have hyy : ⟪y,y⟫ = 0 := by
      change ⟪y,W x - z • x⟫ = 0
      rw [inner_sub_right, hoff x y hyx, inner_smul_right, hyx, mul_zero, sub_zero]
    exact ⟨z, sub_eq_zero.mp (inner_self_eq_zero.mp hyy)⟩
  by_cases hn : ∃ u : H, u ≠ 0
  · obtain ⟨u,hu⟩ := hn
    obtain ⟨a,_,ha,_,_⟩ := normalize_vector hu
    obtain ⟨z,hz⟩ := parallel a
    have haa : ⟪a,a⟫ = 1 := by rw [inner_self_eq_norm_sq_to_K, ha]; simp
    -- The same eigenvalue works on the orthogonal complement of a.
    have orth (b : H) (ho : ⟪a,b⟫ = 0) : W b = z • b := by
      obtain ⟨w,hw⟩ := parallel (a + b)
      rw [map_add, hz, smul_add] at hw
      have he := congrArg (fun v => ⟪a,v⟫) hw
      simp only [inner_add_right, inner_smul_right, haa, ho, hoff b a ho, mul_one,
        mul_zero, add_zero] at he
      rw [← he] at hw
      exact add_left_cancel hw
    refine ⟨z, fun x => ?_⟩
    have hx := orth (x - ⟪a,x⟫ • a)
      (by rw [inner_sub_right, inner_smul_right, haa, mul_one, sub_self])
    rw [map_sub, map_smul, hz, smul_sub, smul_comm ⟪a,x⟫ z] at hx
    exact sub_left_inj.mp hx
  · push_neg at hn
    exact ⟨0, fun x => by simp [hn x]⟩

/-- A bounded complex linear map is nonscalar precisely when it has
a nonzero transition between some two orthogonal unit vectors. -/
theorem nonscalar_iff (W : H →L[ℂ] H) :
    (¬ ∃ z : ℂ, ∀ x, W x = z • x) ↔
      ∃ a b : H, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪b,a⟫ = 0 ∧ ⟪b,W a⟫ ≠ 0 := by
  constructor
  · intro hn
    by_contra! h
    exact hn (scalar_of_zero_transitions W h)
  · rintro ⟨a,b,_,_,ho,ht⟩ ⟨z,hz⟩
    exact ht (by rw [hz, inner_smul_right, ho, mul_zero])

#print axioms nonscalar_iff

end Detector.General
