import UnboundedFamily
import UnitaryGraph

/-!
# Generic instability for autonomous unitary groups

The hypotheses concern the generator graph on two common domain vectors.
The common energy is subtracted for the proof and restored in the result.
-/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Instability
open Detector.Return Detector.Generator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Remove the unperturbed energy E from an orbit. -/
def centerOrbit (E : ℝ) (U : ℝ → H ≃ₗᵢ[ℂ] H) (t : ℝ) : H ≃ₗᵢ[ℂ] H where
  toFun x := Complex.exp (((t * E : ℝ) : ℂ) * Complex.I) • U t x
  invFun x := (U t).symm ((Complex.exp (((t * E : ℝ) : ℂ) * Complex.I))⁻¹ • x)
  left_inv x := by
    dsimp only
    rw [inv_smul_smul₀ (Complex.exp_ne_zero _), LinearIsometryEquiv.symm_apply_apply]
  right_inv x := by
    dsimp only
    rw [LinearIsometryEquiv.apply_symm_apply, smul_inv_smul₀ (Complex.exp_ne_zero _)]
  map_add' x y := by rw [map_add, smul_add]
  map_smul' z x := by rw [map_smul, smul_comm]; rfl
  norm_map' x := by
    change ‖Complex.exp (((t * E : ℝ) : ℂ) * Complex.I) • U t x‖ = ‖x‖
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, LinearIsometryEquiv.norm_map]

theorem centerOrbit_apply (E : ℝ) (U : ℝ → H ≃ₗᵢ[ℂ] H) (t : ℝ) (x : H) :
    centerOrbit E U t x = Complex.exp (((t * E : ℝ) : ℂ) * Complex.I) • U t x := rfl

theorem centerOrbit_deriv {U : ℝ → H ≃ₗᵢ[ℂ] H} {K : H → H → Prop} {E : ℝ} {x y : H}
    (hU : Autonomous K U) (hx : K x (E • x + y)) (t : ℝ) :
    HasDerivAt (fun s => centerOrbit E U s x) (-Complex.I • centerOrbit E U t y) t := by
  have hd := (hU.domain hx t).2
  rw [map_add, ← Complex.coe_smul E x, map_smul] at hd
  have he := ((((hasDerivAt_id' t).mul_const E).ofReal_comp).mul_const Complex.I).cexp
  simp only [centerOrbit_apply]
  convert he.smul hd using 1
  simp only [one_mul]
  module

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {U : P → ℝ → H ≃ₗᵢ[ℂ] H} {K : P → H → H → Prop} {Va Vb : P →L[ℝ] H}
  {E T : ℝ} {a b : H} {p₀ : P}
  [CompleteSpace H] {κ : Type*} (basis : HilbertBasis κ ℂ H)

/-- Open dense directions and a directionwise uniform positive trace-distance
bound for the physical group, with no assumed derivative formulas at nonzero times. -/
theorem autonomous_family (hU : ∀ p, Autonomous (K p) (U p)) (hT : 0 < T)
    (hna : ‖a‖ = 1) (hnb : ‖b‖ = 1) (hba : ⟪b, a⟫ = 0)
    (ha : ∀ p, K p a (E • a + Va p)) (hb : ∀ p, K p b (E • b + Vb p))
    (hw : ⟪b, Va p₀⟫ ≠ 0) :
    IsOpen {V | ⟪b, Va V⟫ ≠ 0} ∧ Dense {V | ⟪b, Va V⟫ ≠ 0} ∧
    ∀ V : P, ⟪b, Va V⟫ ≠ 0 → ∃ k : ℝ, 0 < k ∧
      ∀ᶠ c in 𝓝[≠] (0 : ℝ), ⟪b, U (c • V) T a⟫ ≠ 0 ∧
        ∀ σ ∈ recurrent basis (U (c • V) T), k ≤ singularNorm (rankOne a - σ) / 2 := by
  have h0 (p : P) (x : H) : centerOrbit E (U p) 0 x = x := by
    simp [centerOrbit_apply, (hU p).zero]
  obtain ⟨hop, hd, hr⟩ := unbounded_family basis h0 hT hna hnb hba
    (fun p => centerOrbit_deriv (hU p) (ha p)) (fun p => centerOrbit_deriv (hU p) (hb p)) hw
  refine ⟨hop, hd, ?_⟩
  intro V hV
  obtain ⟨k, hk, hgap⟩ := hr V hV
  refine ⟨k, hk, ?_⟩
  filter_upwards [hgap] with c hc
  obtain ⟨hne, hdist⟩ := hc
  rw [centerOrbit_apply, inner_smul_right] at hne
  rw [phase_fixed basis (Complex.exp_ne_zero _) (centerOrbit_apply E (U (c • V)) T)] at hdist
  exact ⟨right_ne_zero_of_mul hne, hdist⟩

#print axioms centerOrbit_apply
#print axioms centerOrbit_deriv
#print axioms autonomous_family
end Detector.Instability
