import Detector

/-!
The compression of the transverse interaction to a resonant free energy
eigenspace has just two off-diagonal dyads.  This module starts with that
operator, allows an arbitrary orthogonal complement and classifies *all*
nonzero eigenvalues and their eigenspaces.  No two-level truncation of the
full interacting dynamics is asserted.
-/

noncomputable section
open scoped ComplexInnerProductSpace
namespace Detector.Resonant
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {a b v : H} {r : ℝ} {z : ℂ}

def block (r : ℝ) (a b : H) : H →L[ℂ] H :=
  (r : ℂ) • ((innerSL ℂ b).smulRight a + (innerSL ℂ a).smulRight b)

theorem block_apply (r : ℝ) (a b v : H) :
    block r a b v = (r : ℂ) • (⟪b,v⟫ • a + ⟪a,v⟫ • b) := rfl

def plus (a b : H) := (Real.sqrt 2 : ℂ)⁻¹ • (a+b)
def minus (a b : H) := (Real.sqrt 2 : ℂ)⁻¹ • (a-b)

private theorem rt_nonzero : (Real.sqrt 2 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num)).ne'

theorem aligned_sum (a b : H) :
    plus a b + minus a b = (Real.sqrt 2 : ℂ) • a := by
  have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  rw [plus, minus, ← smul_add, add_add_sub_cancel, ← two_smul ℂ a, ← hs, sq,
    mul_smul, inv_smul_smul₀ rt_nonzero]

private theorem normalized {x : H} (h : ‖x‖^2 = 2) :
    ‖(Real.sqrt 2 : ℂ)⁻¹ • x‖ = 1 := by
  have hx : ‖x‖ = Real.sqrt 2 := by
    rw [← h, Real.sqrt_sq (norm_nonneg _)]
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), hx, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne']

theorem orthonormal_pair (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0) :
    ‖plus a b‖ = 1 ∧ ‖minus a b‖ = 1 ∧ ⟪plus a b,minus a b⟫ = 0 := by
  have hba : ⟪b,a⟫ = 0 := by rw [← inner_conj_symm, hab, map_zero]
  refine ⟨normalized ?_, normalized ?_, ?_⟩
  · rw [norm_add_sq (𝕜 := ℂ), ha, hb, hab]
    norm_num
  · rw [norm_sub_sq (𝕜 := ℂ), ha, hb, hab]
    norm_num
  · simp [plus, minus, inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right,
      inner_self_eq_norm_sq_to_K, ha, hb, hab, hba]

theorem swap (r : ℝ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0) :
    block r a b a = (r : ℂ) • b ∧ block r a b b = (r : ℂ) • a := by
  have hba : ⟪b,a⟫ = 0 := by rw [← inner_conj_symm, hab, map_zero]
  simp [block_apply,inner_self_eq_norm_sq_to_K, ha, hb, hab, hba]

theorem eigen_pair (r : ℝ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0) :
    block r a b (plus a b) = (r : ℂ) • plus a b ∧
    block r a b (minus a b) = -(r : ℂ) • minus a b := by
  obtain ⟨h1,h2⟩ := swap r ha hb hab
  constructor
  · rw [plus, map_smul, map_add, h1, h2, add_comm ((r : ℂ) • b),
      ← smul_add, smul_comm]
  · rw [minus, map_smul, map_sub, h1, h2, ← smul_sub, ← neg_sub a b,
      smul_neg, smul_neg, neg_smul, smul_comm]

private theorem coordinates (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0)
    (h : block r a b v = z • v) :
    (r : ℂ)*⟪b,v⟫ = z*⟪a,v⟫ ∧ (r : ℂ)*⟪a,v⟫ = z*⟪b,v⟫ := by
  have hba : ⟪b,a⟫ = 0 := by rw [← inner_conj_symm, hab, map_zero]
  have h1 : ⟪a,block r a b v⟫ = ⟪a,z • v⟫ := by rw [h]
  have h2 : ⟪b,block r a b v⟫ = ⟪b,z • v⟫ := by rw [h]
  simp only [block_apply, inner_smul_right, inner_add_right, inner_self_eq_norm_sq_to_K,
    ha, hb, hab, hba] at h1 h2
  simpa using And.intro h1 h2

theorem nonzero_eigenvalue (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0)
    (hr : 0 < r) (hz : z ≠ 0) (hv : v ≠ 0) (h : block r a b v = z • v) :
    z = (r : ℂ) ∨ z = -(r : ℂ) := by
  obtain ⟨h1,h2⟩ := coordinates ha hb hab h
  have hra := Complex.ofReal_ne_zero.mpr hr.ne'
  have hnonzero : ⟪a,v⟫ ≠ 0 := by
    intro hzero
    have hbzero : ⟪b,v⟫ = 0 := (mul_eq_zero.mp (h1.trans (by rw [hzero,mul_zero]))).resolve_left hra
    rw [block_apply,hbzero,hzero,zero_smul,zero_smul,add_zero,smul_zero] at h
    exact hv ((smul_eq_zero.mp h.symm).resolve_left hz)
  apply mul_self_eq_mul_self_iff.mp
  apply mul_right_cancel₀ hnonzero
  rw [mul_assoc, ← h1, mul_left_comm, ← h2, mul_assoc]

theorem simple_plus (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0)
    (hr : 0 < r) (h : block r a b v = (r : ℂ) • v) :
    ∃ t : ℂ, v = t • plus a b := by
  have hra := Complex.ofReal_ne_zero.mpr hr.ne'
  have he := mul_left_cancel₀ hra (coordinates ha hb hab h).1
  rw [block_apply, he, ← smul_add] at h
  refine ⟨⟪a,v⟫ * (Real.sqrt 2 : ℂ), ?_⟩
  rw [plus, mul_smul, smul_inv_smul₀ rt_nonzero]
  exact (smul_right_injective H hra h).symm

theorem simple_minus (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0)
    (hr : 0 < r) (h : block r a b v = -(r : ℂ) • v) :
    ∃ t : ℂ, v = t • minus a b := by
  have hra := Complex.ofReal_ne_zero.mpr hr.ne'
  have he : ⟪b,v⟫ = -⟪a,v⟫ := by
    apply mul_left_cancel₀ hra
    rw [(coordinates ha hb hab h).1, neg_mul, mul_neg]
  rw [block_apply, he, neg_smul, neg_add_eq_sub, ← smul_sub, ← neg_sub a b,
    smul_neg, smul_neg, neg_smul, neg_inj] at h
  refine ⟨⟪a,v⟫ * (Real.sqrt 2 : ℂ), ?_⟩
  rw [minus, mul_smul, smul_inv_smul₀ rt_nonzero]
  exact (smul_right_injective H hra h).symm

#print axioms aligned_sum
#print axioms orthonormal_pair
#print axioms swap
#print axioms eigen_pair
#print axioms nonzero_eigenvalue
#print axioms simple_plus
#print axioms simple_minus

end Detector.Resonant
