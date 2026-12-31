import Detector

/-! Operational fixed-state distance for a pure reference. All definitions are
over the original, arbitrary complex Hilbert space, without a dimension cutoff.
Trace-class terminology is interpreted via countable pure-state ensembles.
The equality with half the trace norm for the pure reference is justified
in the manuscript, not imported here as an axiom. -/
noncomputable section
open Filter Topology Asymptotics
open scoped ComplexInnerProductSpace
namespace Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A bounded self-adjoint state given as a countable convex mixture of rays. -/
def NormalState (σ : H →L[ℂ] H) : Prop :=
  (∀ v u, ⟪σ v,u⟫ = ⟪v,σ u⟫) ∧
  ∃ (ι : Type) (_ : Countable ι) (p : ι → ℝ) (e : ι → H),
    (∀ i, 0 ≤ p i) ∧ HasSum p 1 ∧ (∀ i, ‖e i‖ = 1) ∧
    ∀ v, HasSum (fun i => (p i : ℂ) • (⟪e i,v⟫ • e i)) (σ v)

def tests (ψ : H) (σ : H →L[ℂ] H) : Set ℝ :=
  {r | ∃ v : H, ‖v‖ ≤ 1 ∧ r = |‖⟪ψ,v⟫‖^2 - (⟪v,σ v⟫).re|}

def distance (ψ : H) (σ : H →L[ℂ] H) : ℝ := sSup (tests ψ σ)

theorem test_le (ψ : H) (σ : H →L[ℂ] H) (v : H) (hv : ‖v‖ ≤ 1) :
    |‖⟪ψ,v⟫‖^2 - (⟪v,σ v⟫).re| ≤ distance ψ σ := by
  refine le_csSup ?_ ⟨v,hv,rfl⟩
  refine ⟨‖ψ‖^2 + ‖σ‖, ?_⟩
  rintro _ ⟨u,hu,rfl⟩
  have h₁ := (norm_inner_le_norm (𝕜 := ℂ) ψ u).trans
    (mul_le_of_le_one_right (norm_nonneg ψ) hu)
  have h₂ := (Complex.abs_re_le_norm ⟪u,σ u⟫).trans
    ((norm_inner_le_norm u (σ u)).trans ((mul_le_of_le_one_left (norm_nonneg _) hu).trans
      ((σ.le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg _) hu))))
  have h₃ := abs_sub (‖⟪ψ,u⟫‖^2) (⟪u,σ u⟫).re
  rw [abs_of_nonneg (sq_nonneg ‖⟪ψ,u⟫‖)] at h₃
  exact h₃.trans (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) h₂)

theorem distance_le {ψ : H} {σ : H →L[ℂ] H} {d : ℝ}
    (h : ∀ v, ‖v‖ ≤ 1 → |‖⟪ψ,v⟫‖^2 - (⟪v,σ v⟫).re| ≤ d) :
    distance ψ σ ≤ d := by
  refine csSup_le ⟨_,0,by simp,rfl⟩ ?_
  rintro _ ⟨v,hv,rfl⟩
  exact h v hv

def costs (ψ : H) (U : H ≃ₗᵢ[ℂ] H) : Set ℝ :=
  {r | ∃ σ, NormalState σ ∧ (∀ v, U (σ v) = σ (U v)) ∧ r = distance ψ σ}

def gap (ψ : H) (U : H ≃ₗᵢ[ℂ] H) : ℝ := sInf (costs ψ U)

theorem costs_lower (ψ : H) (U : H ≃ₗᵢ[ℂ] H) : 0 ∈ lowerBounds (costs ψ U) := by
  rintro _ ⟨σ,_,_,rfl⟩
  exact (abs_nonneg _).trans (test_le ψ σ 0 (by simp))

/-- Identity evolution fixes the pure input. -/
theorem gap_zero {ψ : H} (hψ : ‖ψ‖ = 1) {U : H ≃ₗᵢ[ℂ] H} (hu : ∀ v, U v = v) :
    gap ψ U = 0 := by
  let σ := (innerSL ℂ ψ).smulRight ψ
  have hs : NormalState σ := by
    refine ⟨?_, Unit, inferInstance, fun _ => 1, fun _ => ψ, fun _ => zero_le_one,
      by simp, fun _ => hψ, ?_⟩
    · intro v u
      change ⟪⟪ψ,v⟫ • ψ,u⟫ = ⟪v,⟪ψ,u⟫ • ψ⟫
      rw [inner_smul_left,inner_smul_right,inner_conj_symm,mul_comm]
    · intro v
      simp [σ]
  have hm : distance ψ σ ∈ costs ψ U :=
    ⟨σ,hs,fun v => by rw [hu,hu],rfl⟩
  refine le_antisymm ((csInf_le ⟨0,costs_lower ψ U⟩ hm).trans (distance_le ?_))
    (le_csInf ⟨_,hm⟩ (costs_lower ψ U))
  intro v _
  change |‖⟪ψ,v⟫‖^2 - (⟪v,⟪ψ,v⟫ • ψ⟫).re| ≤ 0
  rw [inner_smul_right, ← inner_conj_symm v ψ, Complex.mul_conj]
  rw [Complex.ofReal_re, Complex.normSq_eq_norm_sq, sub_self, abs_zero]

/-- Quantitative preparation bound. Only the sum of the two eigenvectors
must approximate √2 ψ. This gives quadratic accuracy, even if each vector
has a first-order perturbation. -/
theorem sum_bound {a b ψ : H} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a,b⟫ = 0) (hψ : ‖ψ‖ = 1) :
    2 - ‖a+b-(Real.sqrt 2 : ℂ) • ψ‖^2 ≤ (‖⟪a,ψ⟫‖ + ‖⟪b,ψ⟫‖)^2 := by
  have h₁ : ‖a+b‖^2 = 2 := by
    rw [norm_add_sq (𝕜 := ℂ), ha,hb,hab]
    norm_num
  have h₂ : ‖(Real.sqrt 2 : ℂ) • ψ‖^2 = 2 := by
    rw [norm_smul, hψ, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [norm_sub_sq (𝕜 := ℂ), h₁, h₂, inner_smul_right,inner_add_left]
  change 2 - (2 - 2 * ((Real.sqrt 2 : ℂ) * (⟪a,ψ⟫ + ⟪b,ψ⟫)).re + 2) ≤ _
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.add_re]
  have h₃ := mul_le_mul_of_nonneg_left
    (add_le_add (Complex.re_le_norm ⟪a,ψ⟫) (Complex.re_le_norm ⟪b,ψ⟫))
    (Real.sqrt_nonneg 2)
  nlinarith [sq_nonneg (‖⟪a,ψ⟫‖ + ‖⟪b,ψ⟫‖ - Real.sqrt 2),
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem quadratic_sandwich {u v r e d : ℝ}
    (hr : r^2 = 1 - u^2 - v^2) (hs : 2 - e^2 ≤ (u + v)^2)
    (hlo : u * v ≤ d) (hhi : d ≤ 1/2 + r^2) :
    |d - 1/2| ≤ e^2 / 2 := by
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg r]
  · nlinarith [sq_nonneg (u-v)]

#print axioms test_le
#print axioms distance_le
#print axioms gap_zero
#print axioms sum_bound
#print axioms quadratic_sandwich
end Detector.Return
