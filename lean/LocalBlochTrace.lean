import LocalBlochJoint
import DensityTrace

/-!
# Ensemble tests and the singular-value trace norm

This file relates the operational tolerance of LocalBlochJoint to
Detector.Return.singularNorm.  No finite-dimensionality assumption is
made on the spectator field.  The two ensembles need not be orthogonal.
-/
noncomputable section
namespace Detector.LocalBloch
open Detector.Return FieldCuts
open scoped ComplexInnerProductSpace ComplexConjugate
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {I : Type} {ψ : I → H}

/-- The density operator of a family of unnormalized vectors. -/
def den (ψ : I → H) := ∑' i, rankOne (ψ i)

theorem den_apply (h : HasSum (fun i => ‖ψ i‖^2) 1) (v : H) :
    HasSum (fun i => ⟪ψ i,v⟫ • ψ i) (den ψ v) := by
  have hs : Summable (fun i => rankOne (ψ i)) := by
    apply Summable.of_norm_bounded _ h.summable
    intro i
    apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _)
    intro x
    change ‖⟪ψ i,x⟫ • ψ i‖ ≤ _
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)).trans_eq (by ring)
  exact (ContinuousLinearMap.apply ℂ H v).hasSum hs.hasSum

omit [CompleteSpace H] in
private theorem squares_sum {κ : Type*} (b : HilbertBasis κ ℂ H) {v : I → H}
    (h : Summable (fun i => ‖v i‖^2)) :
    Summable (fun ij : I × κ => ‖⟪b ij.2,v ij.1⟫‖^2) := by
  apply (summable_prod_of_nonneg (fun ij => sq_nonneg _)).mpr
  exact ⟨fun i => (basis_sum_sq b (v i)).summable, by
    simpa only [(basis_sum_sq b _).tsum_eq] using h⟩

theorem den_pairing {κ : Type*} (b : HilbertBasis κ ℂ H)
    (h : HasSum (fun i => ‖ψ i‖^2) 1) (A : H →L[ℂ] H) (hA : ‖A‖ ≤ 1) :
    HasSum (fun j => ⟪b j,A (den ψ (b j))⟫) (∑' i, ⟪ψ i,A (ψ i)⟫) := by
  let f : I × κ → ℂ := fun ij => ⟪ψ ij.1,b ij.2⟫ * ⟪b ij.2,A (ψ ij.1)⟫
  have hx : Summable (fun i => ‖A (ψ i)‖^2) := by
    apply Summable.of_nonneg_of_le (fun i => sq_nonneg _) _ h.summable
    intro i
    exact pow_le_pow_left₀ (norm_nonneg _) ((A.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hA)) 2
  have hm : Summable f := by
    refine Summable.of_norm_bounded _ ((squares_sum b h.summable).add (squares_sum b hx)) ?_
    rintro ⟨i,j⟩
    dsimp [f]
    rw [norm_mul,norm_inner_symm (ψ i) (b j)]
    nlinarith [sq_nonneg (‖⟪b j,ψ i⟫‖ - ‖⟪b j,A (ψ i)⟫‖)]
  have hr : HasSum (fun i => ⟪ψ i,A (ψ i)⟫) (∑' ij, f ij) :=
    hm.hasSum.prod_fiberwise (fun i => b.hasSum_inner_mul_inner (ψ i) (A (ψ i)))
  rw [hr.tsum_eq]
  have hswap : HasSum (fun ji : κ × I => f (ji.2,ji.1)) (∑' ij, f ij) :=
    (Equiv.prodComm κ I).hasSum_iff.mpr hm.hasSum
  apply hswap.prod_fiberwise
  intro j
  apply ((innerSL ℂ (b j)).hasSum (A.hasSum (den_apply h (b j)))).congr_fun
  intro i
  simp only [f,map_smul,innerSL_apply,inner_smul_right,smul_eq_mul]

theorem den_normal (h : HasSum (fun i => ‖ψ i‖^2) 1) : NormalState (den ψ) := by
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℂ H
  apply (density_iff b).mp
  refine ⟨?_,?_,?_⟩
  · intro x y
    have h₁ := (innerSL ℂ y).hasSum (den_apply h x)
    have h₂ := (innerSL ℂ x).hasSum (den_apply h y)
    have h₃ := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasSum h₁
    simp only [innerSL_apply,inner_smul_right,ContinuousLinearEquiv.coe_coe,Complex.conjCLE_apply,map_mul,
      inner_conj_symm,mul_comm] at h₂ h₃
    exact h₃.unique h₂
  · intro x
    have hh := Complex.hasSum_re ((innerSL ℂ x).hasSum (den_apply h x))
    refine hh.nonneg ?_
    intro i
    rw [innerSL_apply,inner_smul_right,← inner_conj_symm x (ψ i),Complex.mul_conj,Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  · have hh := Complex.hasSum_re (den_pairing b h (ContinuousLinearMap.id ℂ H) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by simp)))
    have he : (∑' i, ⟪ψ i,ψ i⟫) = 1 := by
      simp only [inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow]
      simpa only [Complex.ofReal_pow] using (Complex.hasSum_ofReal.mpr h).tsum_eq.trans Complex.ofReal_one
    simpa only [ContinuousLinearMap.id_apply,he,Complex.one_re] using hh

omit [CompleteSpace H] in
private theorem den_sum (h : HasSum (fun i => ‖ψ i‖^2) 1)
    (A : H →L[ℂ] H) (hA : ‖A‖ ≤ 1) :
    Summable (fun i => ⟪ψ i,A (ψ i)⟫) := by
  apply Summable.of_norm_bounded _ h.summable
  intro i
  rw [pow_two]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((A.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hA)) (norm_nonneg _))

private theorem den_real {κ : Type*} (b : HilbertBasis κ ℂ H) {φ : I → H}
    (h : HasSum (fun i => ‖ψ i‖^2) 1) (h' : HasSum (fun i => ‖φ i‖^2) 1)
    (A : H →L[ℂ] H) (hA : ‖A‖ ≤ 1) :
    ∑' i, (⟪ψ i,A (ψ i)⟫.re - ⟪φ i,A (φ i)⟫.re) =
      (∑' j, ⟪b j,A ((den ψ - den φ) (b j))⟫).re := by
  have hm := (den_pairing b h A hA).sub (den_pairing b h' A hA)
  simp only [ContinuousLinearMap.sub_apply,map_sub,inner_sub_right,hm.tsum_eq]
  exact (Complex.hasSum_re ((den_sum h A hA).hasSum.sub (den_sum h' A hA).hasSum)).tsum_eq

theorem dual_iff {φ : I → H} {k : ℝ}
    (h : HasSum (fun i => ‖ψ i‖^2) 1) (h' : HasSum (fun i => ‖φ i‖^2) 1) :
    (∀ A : H →ₗ[ℂ] H, (∀ v, ‖A v‖ ≤ ‖v‖) →
      |∑' i, (⟪ψ i,A (ψ i)⟫.re - ⟪φ i,A (φ i)⟫.re)| ≤ 2*k) ↔
    singularNorm (den ψ - den φ) / 2 ≤ k := by
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℂ H
  have ht := mixed_difference (den_normal h) (den_normal h')
  rw [← (trace_duality b ht).2.2.1,div_le_iff₀ (by norm_num : (2:ℝ) > 0),mul_comm k]
  change _ ↔ sSup (dualValues b (den ψ - den φ)) ≤ _
  constructor
  · intro hu
    refine csSup_le ?_ ?_
    · exact ⟨_,0,by simp,rfl⟩
    rintro _ ⟨A,hA,rfl⟩
    let r := ∑' j, ⟪b j,A ((den ψ - den φ) (b j))⟫
    obtain ⟨c,hc,hcr⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ (c*r).re = ‖r‖ := by
      by_cases hz : r = 0
      · exact ⟨1,norm_one,by simp [hz]⟩
      refine ⟨conj r / ‖r‖,?_,?_⟩
      · rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_norm,
          div_self (norm_ne_zero_iff.mpr hz)]
      · rw [div_mul_eq_mul_div,Complex.conj_mul']
        simp [pow_two,Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)]
    let B := c • A
    have hB : ‖B‖ ≤ 1 := by simpa [B,norm_smul,hc] using hA
    have hv := hu B.toLinearMap (fun v => (B.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hB))
    change |∑' i, (⟪ψ i,B (ψ i)⟫.re - ⟪φ i,B (φ i)⟫.re)| ≤ _ at hv
    rw [den_real b h h' B hB] at hv
    simp only [B,ContinuousLinearMap.smul_apply,inner_smul_right,tsum_mul_left] at hv
    change |(c*r).re| ≤ _ at hv
    rwa [hcr,abs_norm] at hv
  · intro hu A hA
    let B := A.mkContinuous 1 (by simpa using hA)
    have hB : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by
      intro x; simpa [B] using hA x)
    change |∑' i, (⟪ψ i,B (ψ i)⟫.re - ⟪φ i,B (φ i)⟫.re)| ≤ _
    rw [den_real b h h' B hB]
    exact (Complex.abs_re_le_norm _).trans ((le_csSup ((trace_class_iff b _).mp ht)
      ⟨B,hB,rfl⟩).trans hu)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {θ k p x y z u v w : ℝ} {ξ : I → J F}

theorem total (h : Reads ξ false (1-p) x y z) (h' : Reads ξ true p u v w) :
    HasSum (fun i => ‖ξ i‖^2) 1 := by
  have ht := h.mass.add h'.mass
  rw [sub_add_cancel] at ht
  exact ht.congr_fun (fun i => norm_split _)

private theorem phase_inv (θ : ℝ) : conj (phase θ) * phase θ = 1 := by
  rw [Complex.conj_mul',phase_norm]
  simp

def step (θ : ℝ) : J F ≃ₗᵢ[ℂ] J F where
  toFun := W θ
  invFun v := pair (v false) (pair (phase θ • v true false) (conj (phase θ) • v true true))
  left_inv v := by
    apply PiLp.ext; intro i; apply PiLp.ext; intro j
    cases i <;> cases j <;> simp [W,smul_smul,phase_inv,mul_comm (phase θ) (conj _)]
  right_inv v := by
    apply PiLp.ext; intro i; apply PiLp.ext; intro j
    cases i <;> cases j <;> simp [W,smul_smul,phase_inv,mul_comm (phase θ) (conj _)]
  map_add' v w := by
    apply PiLp.ext; intro i; apply PiLp.ext; intro j
    cases i <;> cases j <;> simp [W,smul_add]
  map_smul' c v := by
    apply PiLp.ext; intro i; apply PiLp.ext; intro j
    cases i <;> cases j <;> simp [W,smul_comm (phase θ) c,smul_comm (conj (phase θ)) c]
  norm_map' := W_unit θ

variable [CompleteSpace F]

theorem den_rotate (U : H ≃ₗᵢ[ℂ] H) (h : HasSum (fun i => ‖ψ i‖^2) 1) :
    den (fun i => U (ψ i)) =
      (U : H →L[ℂ] H).comp ((den ψ).comp (U.symm : H →L[ℂ] H)) := by
  have hm : HasSum (fun i => ‖U (ψ i)‖^2) 1 := by simpa only [LinearIsometryEquiv.norm_map] using h
  apply ContinuousLinearMap.ext
  intro a
  apply (den_apply (ψ := fun i => U (ψ i)) hm a).unique
  apply ((U : H →L[ℂ] H).hasSum (den_apply h (U.symm a))).congr_fun
  intro i
  change ⟪U (ψ i),a⟫ • U (ψ i) = U (⟪ψ i,U.symm a⟫ • ψ i)
  have he := U.inner_map_map (ψ i) (U.symm a)
  rw [LinearIsometryEquiv.apply_symm_apply] at he
  rw [he,map_smul]

theorem rotated (θ : ℝ) (h : HasSum (fun i => ‖ξ i‖^2) 1) :
    den (fun i => W θ (ξ i)) =
      (step (F := F) θ : J F →L[ℂ] J F).comp
        ((den ξ).comp ((step (F := F) θ).symm : J F →L[ℂ] J F)) :=
  den_rotate (step (F := F) θ) h

theorem within_iff (h : HasSum (fun i => ‖ξ i‖^2) 1) :
    Within ξ θ k ↔
      singularNorm ((step (F := F) θ : J F →L[ℂ] J F).comp
        ((den ξ).comp ((step (F := F) θ).symm : J F →L[ℂ] J F)) - den ξ) / 2 ≤ k := by
  rw [← rotated θ h]
  have hm : HasSum (fun i => ‖W θ (ξ i)‖^2) 1 := by simpa only [W_unit] using h
  exact dual_iff (ψ := fun i => W θ (ξ i)) hm h

theorem all_normal (ρ : H →L[ℂ] H) :
    NormalState ρ ↔ ∃ (ι : Type) (ψ : ι → H), HasSum (fun i => ‖ψ i‖^2) 1 ∧ ρ = den ψ := by
  constructor
  · rintro ⟨_,ι,_,p,e,hp,hs,he,hv⟩
    let ψ := fun i => (Real.sqrt (p i):ℂ) • e i
    have hm : HasSum (fun i => ‖ψ i‖^2) 1 := hs.congr_fun (fun i => by
      dsimp only [ψ]
      rw [norm_smul,he,mul_one,Complex.norm_real,
        Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hp i)])
    refine ⟨ι,ψ,hm,?_⟩
    apply ContinuousLinearMap.ext
    intro v
    apply (hv v).unique
    apply (den_apply hm v).congr_fun
    intro i
    simp only [ψ,inner_smul_left,Complex.conj_ofReal,smul_smul]
    rw [mul_comm ((Real.sqrt (p i):ℂ) * _),← mul_assoc,← pow_two,← Complex.ofReal_pow,
      Real.sq_sqrt (hp i)]
  · rintro ⟨ι,ψ,h,rfl⟩
    exact den_normal h

omit [CompleteSpace F] in
theorem read_exists {i : Bool} {m : ℝ} (h : HasSum (fun j => ‖ξ j i‖^2) m) :
    ∃ x y z, Reads ξ i m x y z := by
  have hv (g : Joint F → ℝ) (hg : ∀ a, |g a| ≤ ‖a‖^2) : Summable (fun j => g (ξ j i)) :=
    Summable.of_norm_bounded _ h.summable (fun j => by rw [Real.norm_eq_abs]; exact hg _)
  have hx := hv X (fun a => (spin_ball a).abscissa (sq_nonneg _))
  have hy := hv Y (fun a => le_of_sq_le_sq (by
    rw [sq_abs]
    exact (show Y a^2 ≤ X a^2 + Y a^2 + Z a^2 by
      linarith [sq_nonneg (X a),sq_nonneg (Z a)]).trans (spin_ball a)) (sq_nonneg _))
  have hz := hv Z (fun a => le_of_sq_le_sq (by
    rw [sq_abs]
    exact (show Z a^2 ≤ X a^2 + Y a^2 + Z a^2 by
      linarith [sq_nonneg (X a),sq_nonneg (Y a)]).trans (spin_ball a)) (sq_nonneg _))
  exact ⟨_,_,_,h,hx.hasSum,hy.hasSum,hz.hasSum⟩

#print axioms all_normal
#print axioms read_exists

#print axioms den_normal
#print axioms den_pairing

#print axioms dual_iff
#print axioms rotated
#print axioms within_iff
end Detector.LocalBloch
