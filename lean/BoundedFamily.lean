import AffineEvolutionDomain
import AffineAnalytic
import ReturnNull

/-! Main theorem for the bounded affine family of the first article.
Only a free unitary group with its infinitesimal generator and a
bounded selfadjoint perturbation map are supplied. The family is constructed. -/
open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
namespace Detector.General.Affine
open Detector.Generator Detector.General.AnalyticEndpoint
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : H → H → Prop} {U : ℝ → H ≃ₗᵢ[ℂ] H}
  (hU : Autonomous K U) (J : P →L[ℝ] (H →L[ℂ] H))
  (hs : ∀ p x y, ⟪x,J p y⟫ = ⟪J p x,y⟫)

def dynamics (p : P) : ℝ → H ≃ₗᵢ[ℂ] H := perturbed hU (J p) (hs p)

theorem generates (p : P) :
    Autonomous (fun x y => K x (y - J p x)) (dynamics hU J hs p) :=
  perturbed_autonomous hU (J p) (hs p)

theorem unique_dynamics (G : P → ℝ → H ≃ₗᵢ[ℂ] H)
    (hG : ∀ p, Autonomous (fun x y => K x (y - J p x)) (G p)) :
    G = dynamics hU J hs :=
  funext fun p => unique_group (hG p) (generates hU J hs p)

theorem zero_parameter : dynamics hU J hs 0 = U := by
  apply unique_group (generates hU J hs 0)
  simpa only [map_zero,ContinuousLinearMap.zero_apply,sub_zero] using hU

theorem bounded_family (S : H ≃ₗᵢ[ℂ] H) (T : ℝ) :
    let G := dynamics hU J hs
    let E := endpoint G S T
    (∀ p, AdjGraph (fun x y => K x (y - J p x))) ∧
    (∀ p q, ‖(E q : H →L[ℂ] H) - (E p : H →L[ℂ] H)‖ ≤ |T| * ‖J q - J p‖) ∧
    (∀ p v : P, ∃ F : ℂ → H →L[ℂ] H, AnalyticOnNhd ℂ F Set.univ ∧
      ∀ (s : ℝ) (x : H), E (p+s • v) x = E p (F s x)) ∧
    ((∀ p, AllReturns E p) ∨
      (IsClosed {p | AllReturns E p} ∧ interior {p | AllReturns E p} = ∅ ∧
       ∃ a : H, ‖a‖ = 1 ∧ IsOpen {p | ¬RayReturns E a p} ∧ Dense {p | ¬RayReturns E a p})) := by
  intro G E
  have hd := dense_domain hU
  have hg := generates hU J hs
  refine ⟨fun p => selfadjoint (hg p),?_,analytic_extension hd hg S T,physical_dichotomy hd hg S T⟩
  intro p q
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖S (G q T x) - S (G p T x)‖ ≤ _
  rw [← map_sub,LinearIsometryEquiv.norm_map,← map_sub]
  exact vector_bound hd hg p q x T

theorem finite_parameter [MeasurableSpace P] [BorelSpace P] [FiniteDimensional ℝ P]
    (μ : Measure P) [μ.IsAddHaarMeasure] [SFinite μ]
    (S : H ≃ₗᵢ[ℂ] H) (T : ℝ) {w : P}
    (hw : ¬AllReturns (endpoint (dynamics hU J hs) S T) w) :
    let E := endpoint (dynamics hU J hs) S T
    μ {p | AllReturns E p} = 0 ∧ ∃ a : H, ‖a‖ = 1 ∧ μ {p | RayReturns E a p} = 0 :=
  null_returns μ _ (fun x => S.continuous.comp (strong (dense_domain hU) (generates hU J hs) x T))
    (line_analytic (dense_domain hU) (generates hU J hs) S T) hw

#print axioms generates
#print axioms unique_dynamics
#print axioms zero_parameter
#print axioms bounded_family
#print axioms finite_parameter
end Detector.General.Affine
