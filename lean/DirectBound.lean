import Joint42

/-!
# A spectral-input-free lower bound from the one-circuit transition

No branch continuation or eigenvector hypothesis is needed in this module.
A fixed state is tested against the given pure input before and after evolution.
The resulting bound holds on the full explicit interval of Theorem 4.1.
It does not assert the existence of an invariant normal state.
-/

open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ψ : H} {σ : H →L[ℂ] H} {U : H ≃ₗᵢ[ℂ] H}

/-- A rank-one test supremum controls the operator difference on unit vectors. -/
theorem diff_unit (ψ : H) (hσ : NormalState σ) {v : H} (hv : ‖v‖ = 1) :
    ‖⟪ψ,v⟫ • ψ - σ v‖ ≤ distance ψ σ := by
  let A : H →L[ℂ] H := (innerSL ℂ ψ).smulRight ψ - σ
  have happ (x : H) : A x = ⟪ψ,x⟫ • ψ - σ x := rfl
  have hs (x y : H) : ⟪A x,y⟫ = ⟪x,A y⟫ := by
    rw [happ,happ,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
      inner_conj_symm,hσ.1,mul_comm]
  have ht (x : H) (hx : ‖x‖ ≤ 1) : |(⟪x,A x⟫).re| ≤ distance ψ σ := by
    rw [happ,inner_sub_right,inner_smul_right,Complex.sub_re,
      ← inner_conj_symm x ψ,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    exact test_le ψ σ x hx
  change ‖A v‖ ≤ _
  by_cases hz : A v = 0
  · rw [hz,norm_zero]
    exact (abs_nonneg _).trans (test_le ψ σ v hv.le)
  let a := (‖A v‖:ℂ)⁻¹ • A v
  have hn := norm_ne_zero_iff.mpr hz
  have ha : ‖a‖ = 1 := by
    dsimp [a]
    rw [norm_smul,norm_inv,Complex.norm_real,norm_norm,inv_mul_cancel₀ hn]
  have he : (‖A v‖:ℂ) • a = A v := smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hn) _
  have hb : ‖⟪a,A v⟫‖ = ‖A v‖ := by
    calc
      _ = ‖⟪a,(‖A v‖:ℂ) • a⟫‖ := by rw [he]
      _ = _ := by
        rw [inner_smul_right,inner_self_eq_norm_sq_to_K,ha]
        simp
  exact hb ▸ PhaseWitness.offdiag hs ht ha hv

/-- The orthogonal component of the one-circuit output is at most twice
the distance from the initial pure state to each fixed normal state. -/
theorem residual_bound (hψ : ‖ψ‖ = 1) (hσ : NormalState σ)
    (hf : ∀ v, U (σ v) = σ (U v)) :
    ‖U ψ - ⟪ψ,U ψ⟫ • ψ‖ ≤ 2 * distance ψ σ := by
  have h₁ := diff_unit ψ hσ hψ
  rw [inner_self_eq_norm_sq_to_K,hψ] at h₁
  simp only [RCLike.ofReal_one,one_pow,one_smul] at h₁
  have h₂ := diff_unit ψ hσ ((U.norm_map ψ).trans hψ)
  have he : U ψ - ⟪ψ,U ψ⟫ • ψ =
      U (ψ - σ ψ) - (⟪ψ,U ψ⟫ • ψ - σ (U ψ)) := by
    rw [map_sub,hf,sub_sub_sub_cancel_right]
  rw [he,two_mul]
  apply (norm_sub_le _ _).trans
  rw [U.norm_map]
  exact add_le_add h₁ h₂

#print axioms diff_unit
#print axioms residual_bound
end Detector.Return

namespace Detector.Boson.Smear
open Detector.Return

/-- Direct bound on every fixed normal density for a detector with the
one-circuit obstruction. It follows from the measured ground population. -/
theorem direct_of_obstruction {d : Profile} {T c : ℝ} {q : ℕ}
    {U : Joint F ≃ₗᵢ[ℂ] Joint F} {σ : Joint F →L[ℂ] Joint F}
    (h : Obstruction d T q c U) (hσ : NormalState σ) (hf : ∀ v, U (σ v) = σ (U v)) :
    0 < c^2*(T^2*d.weight q)/16 ∧
      c^2*(T^2*d.weight q)/16 ≤ (distance (d.field.probe c q).e σ)^2 := by
  let R := d.field.probe c q
  have hres := residual_bound R.en hσ hf
  have hl := (R.contractL _).trans hres
  rw [map_sub,map_smul,R.ev,smul_zero,sub_zero] at hl
  have hs := pow_le_pow_left₀ (norm_nonneg _) hl 2
  have hp : 0 < c^2*(T^2*d.weight q)/4 := h.2.1.1
  have hb : c^2*(T^2*d.weight q)/4 ≤ ‖R.L (U R.e)‖^2 := h.2.1.2.1
  change _ ∧ _ ≤ (distance R.e σ)^2
  constructor
  · linarith only [hp]
  · linarith only [hb,hs]

/-- Model-level estimate for any evolution in the interval in Theorem 4.1,
without requiring spectral information for the interacting Hamiltonian. -/
theorem direct_from_41 {a T c : ℝ} {q : ℕ} (p : Smear a)
    (hT : 0 < T) (hq : 0 < q) (ha : 0 < a) (haq : a < T/(4*q)) (hc : c ≠ 0)
    (hsmall : |c| ≤ ParticleData.Probe.radius (2*(p.modes hT referenceAxis_unit).G*T)
      (Real.sqrt (T^2*(p.modes hT referenceAxis_unit).weight q)))
    {U : Joint F ≃ₗᵢ[ℂ] Joint F}
    (hU : ((p.modes hT referenceAxis_unit).field.particle c q).IsEvolution T U)
    {σ : Joint F →L[ℂ] Joint F} (hσ : NormalState σ) (hf : ∀ v, U (σ v) = σ (U v)) :
    let d := p.modes hT referenceAxis_unit
    0 < c^2*(T^2*d.weight q)/16 ∧
      c^2*(T^2*d.weight q)/16 ≤ (distance (d.field.probe c q).e σ)^2 :=
  direct_of_obstruction (p.obstruction_of_evolution hT hq ha haq hc hsmall hU) hσ hf

#print axioms direct_of_obstruction
#print axioms direct_from_41
end Detector.Boson.Smear
end
