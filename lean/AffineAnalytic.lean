import AffineEvolution
import VolterraBound
import DysonEntire

/-! From generators to analytic endpoints. The time T and the final
identification S are fixed while both the base point and direction vary. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.General.Affine
open Detector.Generator Detector.Instability Detector.General.AnalyticEndpoint
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : H → H → Prop} {G : P → ℝ → H ≃ₗᵢ[ℂ] H} {J : P →L[ℝ] (H →L[ℂ] H)}
  (hd : Dense {x | ∃ y, K x y})
  (hG : ∀ p, Autonomous (fun x y => K x (y - J p x)) (G p))

def endpoint (G : P → ℝ → H ≃ₗᵢ[ℂ] H) (S : H ≃ₗᵢ[ℂ] H) (T : ℝ) (p : P) :=
  (G p T).trans S

include hd hG
theorem ray_sum (p v : P) (s : ℝ) (x : H) (T : ℝ) :
    HasSum (fun n => dysonCoeff (fun t => (-Complex.I * (s:ℂ)) •
      rotating (G p) (J v) t) 0 n x T) ((G p T).symm (G (p+s • v) T x)) :=
  volterra_sum (fun a => continuous_const.smul (rotating_strong (G p) (hG p).strong (J v) a))
    (interaction_bound (rotating_bound (G p) (J v)) s)
    (continuous_iff_continuousAt.mpr (fun t => (deriv hd hG p (p+s • v) x t).continuousAt))
    (integral_eq hd hG p v s x) (fun t => by simp) T

theorem ray_error (p v : P) (s : ℝ) (n : ℕ) (x : H) (T : ℝ) :
    ‖(G p T).symm (G (p+s • v) T x) -
      ∑ k ∈ Finset.range n, (s:ℂ)^k • dysonCoeff (fun t => -Complex.I •
        rotating (G p) (J v) t) 0 k x T‖ ≤ (|s| * ‖J v‖ * |T|)^n / (n.factorial:ℝ) * ‖x‖ := by
  simpa only [coefficient_scale,sub_zero] using
    volterra_error (fun a => continuous_const.smul (rotating_strong (G p) (hG p).strong (J v) a))
      (interaction_bound (rotating_bound (G p) (J v)) s)
      (continuous_iff_continuousAt.mpr (fun t => (deriv hd hG p (p+s • v) x t).continuousAt))
      (integral_eq hd hG p v s x) (fun t => by simp) n T

theorem analytic_extension (S : H ≃ₗᵢ[ℂ] H) (T : ℝ) (p v : P) :
    ∃ F : ℂ → H →L[ℂ] H, AnalyticOnNhd ℂ F Set.univ ∧
      ∀ (s : ℝ) (x : H), endpoint G S T (p+s • v) x = endpoint G S T p (F s x) := by
  let A := fun t => -Complex.I • rotating (G p) (J v) t
  have hc : ∀ a, Continuous (fun t => A t a) :=
    fun a => continuous_const.smul (rotating_strong (G p) (hG p).strong (J v) a)
  have hb (t : ℝ) : ‖A t‖ ≤ ‖J v‖ := by
    simpa [A,norm_smul] using rotating_bound (G p) (J v) t
  refine ⟨series hc hb T,entire hc hb T,fun s x => ?_⟩
  have hs := ray_sum hd hG p v s x T
  simp_rw [coefficient_scale] at hs
  have he := hs.unique (series_apply hc hb T (s:ℂ) x)
  rw [← he]
  change S (G (p+s • v) T x) = S (G p T ((G p T).symm (G (p+s • v) T x)))
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem line_analytic (S : H ≃ₗᵢ[ℂ] H) (T : ℝ) (a b : H) (p v : P) :
    AnalyticOnNhd ℝ (fun s : ℝ => ⟪b,endpoint G S T (p+s • v) a⟫) Set.univ := by
  let L := (innerSL ℂ b).comp (endpoint G S T p).toContinuousLinearEquiv.toContinuousLinearMap
  apply analytic_of_ray_series (a := fun n => L (dysonCoeff (fun t => -Complex.I •
    rotating (G p) (J v) t) 0 n a T))
  intro s
  have he : L ((G p T).symm (G (p+s • v) T a)) = ⟪b,endpoint G S T (p+s • v) a⟫ := by
    change ⟪b,S (G p T ((G p T).symm _))⟫ = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [← he]
  simpa only [coefficient_scale,map_smul,smul_eq_mul] using L.hasSum (ray_sum hd hG p v s a T)

theorem physical_dichotomy (S : H ≃ₗᵢ[ℂ] H) (T : ℝ) :
    (∀ p, AllReturns (endpoint G S T) p) ∨
    (IsClosed {p | AllReturns (endpoint G S T) p} ∧
     interior {p | AllReturns (endpoint G S T) p} = ∅ ∧
     ∃ a : H, ‖a‖ = 1 ∧ IsOpen {p | ¬ RayReturns (endpoint G S T) a p} ∧
       Dense {p | ¬ RayReturns (endpoint G S T) a p}) :=
  dichotomy _ (fun x => S.continuous.comp (strong hd hG x T)) (line_analytic hd hG S T)

#print axioms ray_sum
#print axioms ray_error
#print axioms analytic_extension
#print axioms line_analytic
#print axioms physical_dichotomy
end Detector.General.Affine
