import GraphChart
open scoped ComplexInnerProductSpace
open Filter Topology
noncomputable section
namespace Detector.Branch
open Resonant

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem diagonal_block (a b z : H) (r : ℝ) :
    block r a b z = (r:ℂ) • (⟪plus a b,z⟫ • plus a b - ⟪minus a b,z⟫ • minus a b) := by
  have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  have hi : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1/2 := by
    rw [← sq, inv_pow,hs,one_div]
  rw [block_apply,plus,minus,inner_smul_left,inner_smul_left,inner_add_left,
    inner_sub_left,map_inv₀,Complex.conj_ofReal]
  simp only [mul_smul,smul_comm (⟪a,z⟫ + ⟪b,z⟫) (Real.sqrt 2 : ℂ)⁻¹,
    smul_comm (⟪a,z⟫ - ⟪b,z⟫) (Real.sqrt 2 : ℂ)⁻¹]
  rw [← mul_smul (Real.sqrt 2 : ℂ)⁻¹ (Real.sqrt 2 : ℂ)⁻¹,hi,← mul_smul (Real.sqrt 2 : ℂ)⁻¹ (Real.sqrt 2 : ℂ)⁻¹,hi]
  module

theorem axes {a b : H} {r : ℝ} {P A : H →L[ℂ] H}
    (hP : ∀ z, P (P z) = P z) (ha : P a = a) (hb : P b = b)
    (na : ‖a‖ = 1) (nb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0) (hr : 0 < r)
    (h : ∀ z, P (A (P z)) = block r a b z) :
    Axis P A (plus a b) (minus a b) (r:ℂ) ∧
    Axis P A (minus a b) (plus a b) ((-r : ℝ):ℂ) := by
  obtain ⟨n₁,n₂,ho⟩ := orthonormal_pair na nb hab
  have ho' : ⟪minus a b,plus a b⟫ = 0 := by rw [← inner_conj_symm,ho,map_zero]
  have ep : P (plus a b) = plus a b := by simp [plus,ha,hb]
  have em : P (minus a b) = minus a b := by simp [minus,ha,hb]
  have hn : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  refine ⟨⟨hP,ep,em,n₁,n₂,ho,hn,fun z => (h z).trans (diagonal_block a b z r)⟩,
    ⟨hP,em,ep,n₂,n₁,ho',by rw [Complex.ofReal_neg]; exact neg_ne_zero.mpr hn,?_⟩⟩
  intro z
  rw [h,diagonal_block,Complex.ofReal_neg,neg_smul,← smul_neg,neg_sub]

#print axioms diagonal_block
#print axioms axes
end Detector.Branch
