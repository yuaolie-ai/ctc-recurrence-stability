import Detector

/-!
# Theorem 4.2: a lower bound for every invariant state

The ambient complex inner product space may be infinite-dimensional. The
distance witness only needs the bound on differences of probabilities for
rank-one tests. Polarization of this bound is proved below. The eigenvectors
and distinct eigenphases are inputs to this module.
-/

open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
namespace Detector.PhaseWitness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Coherence between distinct one-period phases vanishes in any commuting
operator. Neither eigenspace is required to be one-dimensional. -/
theorem cross_zero {U : H ≃ₗᵢ[ℂ] H} {σ : H →L[ℂ] H} {a b : H} {z w : ℂ}
    (ha : ‖a‖ = 1) (hua : U a = z • a) (hub : U b = w • b) (hne : z ≠ w)
    (hfix : ∀ v, U (σ v) = σ (U v)) : ⟪a,σ b⟫ = 0 := by
  have hz : ‖z‖ = 1 := by
    have h := U.norm_map a
    rwa [hua, norm_smul, ha, mul_one] at h
  have hz' : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have h := U.inner_map_map a (σ b)
  rw [hua, hfix, hub, map_smul, inner_smul_left, inner_smul_right] at h
  have h' : z * ⟪a,σ b⟫ = w * ⟪a,σ b⟫ := by
    calc
      _ = z * (conj z * (w * ⟪a,σ b⟫)) := congrArg (fun u => z * u) h.symm
      _ = _ := by rw [← mul_assoc, hz', one_mul]
  exact (mul_eq_zero.mp (show (z-w)*⟪a,σ b⟫ = 0 by rw [sub_mul,h',sub_self])).resolve_left
    (sub_ne_zero.mpr hne)

/-- Normalize a nonzero vector by a positive real scalar, written in ℂ. -/
private theorem rescale {v : H} (hv : v ≠ 0) :
    ∃ u : H, ‖u‖ = 1 ∧ (‖v‖ : ℂ) • u = v := by
  have ht := norm_ne_zero_iff.mpr hv
  refine ⟨(‖v‖ : ℂ)⁻¹ • v,?_,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr ht) v⟩
  rw [norm_smul,norm_inv,Complex.norm_real,norm_norm,inv_mul_cancel₀ ht]

/-- Extend a numerical radius estimate on the closed unit ball by homogeneity. -/
private theorem quadratic {A : H →L[ℂ] H} {d : ℝ}
    (h : ∀ v, ‖v‖ ≤ 1 → |(⟪v,A v⟫).re| ≤ d) (v : H) :
    |(⟪v,A v⟫).re| ≤ d * ‖v‖^2 := by
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨u,hu,he⟩ := rescale hv
  have hid : (⟪v,A v⟫).re = ‖v‖^2 * (⟪u,A u⟫).re := by
    calc
      _ = (⟪(‖v‖:ℂ) • u,A ((‖v‖:ℂ) • u)⟫).re := by rw [he]
      _ = _ := by
        rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        ring
  rw [hid, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm d]
  exact mul_le_mul_of_nonneg_left (h u hu.le) (sq_nonneg _)

/-- Sharp polarization estimate for the real part, using both signs. -/
private theorem real_offdiag {A : H →L[ℂ] H} {d : ℝ} {a b : H}
    (hs : ∀ v u, ⟪A v,u⟫ = ⟪v,A u⟫)
    (h : ∀ v, ‖v‖ ≤ 1 → |(⟪v,A v⟫).re| ≤ d)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : (⟪a,A b⟫).re ≤ d := by
  have hp := (abs_le.mp (quadratic h (a+b))).2
  have hm := (abs_le.mp (quadratic h (a-b))).1
  have hsym : (⟪b,A a⟫).re = (⟪a,A b⟫).re := by
    rw [← hs b a]
    exact inner_re_symm (𝕜 := ℂ) _ _
  simp only [map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    Complex.add_re,Complex.sub_re,hsym,norm_add_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ),ha,hb] at hp hm
  linarith

/-- The quadratic bound also controls the modulus of every matrix element
between unit vectors. No compactness or finite-dimensionality is used. -/
theorem offdiag {A : H →L[ℂ] H} {d : ℝ} {a b : H}
    (hs : ∀ v u, ⟪A v,u⟫ = ⟪v,A u⟫)
    (h : ∀ v, ‖v‖ ≤ 1 → |(⟪v,A v⟫).re| ≤ d)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ‖⟪a,A b⟫‖ ≤ d := by
  have hd : 0 ≤ d := (abs_nonneg _).trans (h b hb.le)
  calc
    _ ≤ ‖a‖ * ‖A b‖ := norm_inner_le_norm _ _
    _ = ‖A b‖ := by rw [ha, one_mul]
    _ ≤ d := by
      by_cases hzero : A b = 0
      · simpa [hzero] using hd
      obtain ⟨u, hu, he⟩ := rescale hzero
      have hh := real_offdiag hs h hu hb
      have hi : (⟪u,A b⟫).re = ‖A b‖ := by
        calc
          _ = (⟪u,(‖A b‖:ℂ) • u⟫).re := by rw [he]
          _ = _ := by
            rw [inner_smul_right,inner_self_eq_norm_sq_to_K,hu]
            simp
      rwa [hi] at hh

/-- Lower bound for the distance from a pure reference state to every
fixed density operator. The number d bounds all rank-one effect tests. -/
theorem lower_bound {U : H ≃ₗᵢ[ℂ] H} {σ : H →L[ℂ] H} {a b ψ : H} {z w : ℂ} {d : ℝ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hua : U a = z • a) (hub : U b = w • b) (hne : z ≠ w)
    (hfix : ∀ v, U (σ v) = σ (U v)) (hsymm : ∀ v u, ⟪σ v,u⟫ = ⟪v,σ u⟫)
    (hd : ∀ v, ‖v‖ ≤ 1 → |‖⟪ψ,v⟫‖^2 - (⟪v,σ v⟫).re| ≤ d) :
    ‖⟪a,ψ⟫‖ * ‖⟪b,ψ⟫‖ ≤ d := by
  let A : H →L[ℂ] H := (innerSL ℂ ψ).smulRight ψ - σ
  have happ (v : H) : A v = ⟪ψ,v⟫ • ψ - σ v := rfl
  have hs (v u : H) : ⟪A v,u⟫ = ⟪v,A u⟫ := by
    rw [happ,happ,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
      inner_conj_symm,hsymm,mul_comm]
  have ht (v : H) (hv : ‖v‖ ≤ 1) : |(⟪v,A v⟫).re| ≤ d := by
    have hid : (⟪ψ,v⟫ * ⟪v,ψ⟫).re = ‖⟪ψ,v⟫‖^2 := by
      calc
        _ = ‖⟪ψ,v⟫ * ⟪v,ψ⟫‖ := inner_mul_symm_re_eq_norm (𝕜 := ℂ) ψ v
        _ = _ := by rw [norm_mul,norm_inner_symm (𝕜 := ℂ) v ψ,pow_two]
    rw [happ,inner_sub_right,inner_smul_right,Complex.sub_re,hid]
    exact hd v hv
  have h := offdiag hs ht ha hb
  rw [happ,inner_sub_right,inner_smul_right,cross_zero ha hua hub hne hfix,sub_zero,
    norm_mul,norm_inner_symm (𝕜 := ℂ) ψ b,mul_comm] at h
  exact h

#print axioms cross_zero
#print axioms offdiag
#print axioms lower_bound

end Detector.PhaseWitness
end
