import MeasureModel
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! Representation of the vector functionals of a unital star
homomorphism by finite Borel measures on the compact parameter space.
Positivity follows by factoring a nonnegative real function as g* g. -/
open MeasureTheory
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
namespace Detector.Spectral
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096

variable {X : Type} [MetricSpace X]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def complexLift (g : CompactlySupportedContinuousMap X ℝ) : C(X,ℂ) :=
  ⟨fun z => (g z:ℂ),Complex.continuous_ofReal.comp g.continuous⟩

variable (ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (x : H)

def realVector : CompactlySupportedContinuousMap X ℝ →ₗ[ℝ] ℝ where
  toFun g := ⟪x,ρ (complexLift g) x⟫.re
  map_add' g h := by
    have he : complexLift (g+h) = complexLift g + complexLift h := by
      ext z
      exact Complex.ofReal_add _ _
    rw [he,map_add,ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re]
  map_smul' r g := by
    have he : complexLift (r • g) = (r:ℂ) • complexLift g := by
      ext z
      exact Complex.ofReal_mul _ _
    rw [he,map_smul,ContinuousLinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul]
    rfl

theorem realVector_square {g : CompactlySupportedContinuousMap X ℝ} {f : C(X,ℂ)}
    (he : complexLift g = star f * f) :
    realVector ρ x g = ‖ρ f x‖^2 := by
  change ⟪x,ρ (complexLift g) x⟫.re = _
  rw [he,map_mul,map_star,ContinuousLinearMap.star_eq_adjoint]
  change ⟪x,ContinuousLinearMap.adjoint (ρ f) (ρ f x)⟫.re = _
  rw [ContinuousLinearMap.adjoint_inner_right,norm_sq_eq_re_inner (𝕜 := ℂ)]
  rfl

theorem realVector_positive (g : CompactlySupportedContinuousMap X ℝ)
    (hg : 0 ≤ g) : 0 ≤ realVector ρ x g := by
  let f : C(X,ℂ) := ⟨fun z => (Real.sqrt (g z):ℂ),
    Complex.continuous_ofReal.comp g.continuous.sqrt⟩
  have he : complexLift g = star f * f := by
    ext z
    change (g z:ℂ) = conj (Real.sqrt (g z):ℂ) * (Real.sqrt (g z):ℂ)
    rw [Complex.conj_ofReal,← Complex.ofReal_mul,Real.mul_self_sqrt (hg z)]
  rw [realVector_square ρ x he]
  exact sq_nonneg _

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

def vectorMeasure : Measure X := RealRMK.rieszMeasure (realVector_positive ρ x)

theorem vectorMeasure_finite : IsFiniteMeasure (vectorMeasure ρ x) := by
  let g : CompactlySupportedContinuousMap X ℝ :=
    ⟨1,HasCompactSupport.of_compactSpace _⟩
  have he := RealRMK.rieszMeasure_le_of_eq_one (realVector_positive ρ x)
    (f := g) (fun _ => zero_le_one) isCompact_univ (fun _ _ => rfl)
  exact ⟨he.trans_lt ENNReal.ofReal_lt_top⟩

theorem vectorMeasure_norm (f : C(X,ℂ)) :
    ‖ρ f x‖^2 = ∫ z, ‖f z‖^2 ∂vectorMeasure ρ x := by
  let g : CompactlySupportedContinuousMap X ℝ :=
    ⟨⟨fun z => ‖f z‖^2, f.continuous.norm.pow 2⟩,HasCompactSupport.of_compactSpace _⟩
  have he : complexLift g = star f * f := by
    ext z
    change ((‖f z‖^2:ℝ):ℂ) = conj (f z) * f z
    rw [Complex.conj_mul',Complex.ofReal_pow]
  exact (realVector_square ρ x he).symm.trans
    (RealRMK.integral_rieszMeasure (realVector_positive ρ x) g).symm

def realModel : Model X H where
  ρ := ρ
  μ x := vectorMeasure ρ x
  finite x := vectorMeasure_finite ρ x
  normSq f x := vectorMeasure_norm ρ x f

#print axioms realVector_square
#print axioms realVector_positive
#print axioms vectorMeasure_finite
#print axioms vectorMeasure_norm
#print axioms realModel
end Detector.Spectral
