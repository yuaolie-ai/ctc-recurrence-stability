import FixedGap
import Theorem42
import ResonantBlock

/-!
# Exact preparation cost for distinguishable one-period eigenphases

Here `Resonant.plus x y` is the normalized vector (x+y)/√2. Only
the eigenvectors of the one-period unitary enter. The proof does not
assume a detector flip, a perturbative limit, or simple eigenvalues.
-/

open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.General
open Detector.Return Detector.Trial Detector.Resonant

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {κ : Type*} (basis : HilbertBasis κ ℂ H)
  {x y : H} {U : H ≃ₗᵢ[ℂ] H} {z w : ℂ}

/-- Exact value of the infimum in singular-value trace distance. -/
theorem phase_gap (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x,y⟫ = 0)
    (hux : U x = z • x) (huy : U y = w • y) (hne : z ≠ w) :
    singularGap basis (plus x y) U = 1/2 := by
  have hn := (orthonormal_pair hx hy hxy).1
  have h := quadratic_gap hx hy hxy hn hux huy hne
  have ht : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (by norm_num)).ne'
  have he : (Real.sqrt 2 : ℂ) • plus x y = x + y := smul_inv_smul₀ ht _
  rw [he, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div] at h
  rw [singularGap, singular_costs_eq basis hn]
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- Every recurrent normal density is separated by at least one half. -/
theorem phase_gap_lower (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x,y⟫ = 0)
    (hux : U x = z • x) (huy : U y = w • y) (hne : z ≠ w)
    {σ : H →L[ℂ] H} (hσ : σ ∈ recurrent basis U) :
    1/2 ≤ singularNorm (rankOne (plus x y) - σ) / 2 := by
  have hn := (orthonormal_pair hx hy hxy).1
  have hc : singularNorm (rankOne (plus x y) - σ) / 2 ∈ singularCosts basis (plus x y) U :=
    ⟨σ, hσ, rfl⟩
  have hg := phase_gap basis hx hy hxy hux huy hne
  rw [singularGap, singular_costs_eq basis hn] at hg
  rw [singular_costs_eq basis hn] at hc
  exact hg.symm.le.trans (csInf_le ⟨0, costs_lower _ _⟩ hc)

/-- The equally weighted mixture of the two eigenstates is a minimizer. -/
theorem phase_gap_attained (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x,y⟫ = 0)
    (hux : U x = z • x) (huy : U y = w • y) (hne : z ≠ w) :
    mixture x y ∈ recurrent basis U ∧
    singularNorm (rankOne (plus x y) - mixture x y) / 2 = 1/2 := by
  have hn := (orthonormal_pair hx hy hxy).1
  have hm : mixture x y ∈ recurrent basis U :=
    (recurrent_iff basis).mpr ⟨normal_trial hx hy, mixture_fixed hux huy⟩
  refine ⟨hm, le_antisymm ?_ (phase_gap_lower basis hx hy hxy hux huy hne hm)⟩
  have hyx : ⟪y,x⟫ = 0 := by rw [← inner_conj_symm, hxy, map_zero]
  have hp : projection x y (plus x y) = plus x y := by
    rw [plus, map_smul, map_add]
    simp [projection_apply, inner_self_eq_norm_sq_to_K, hx, hy, hxy, hyx]
  have hb := distance_le (upper_bound hx hy hxy hn)
  rw [hp, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hb
  rw [singular_distance hn (normal_trial hx hy), mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact hb

#print axioms phase_gap
#print axioms phase_gap_lower
#print axioms phase_gap_attained
end Detector.General
