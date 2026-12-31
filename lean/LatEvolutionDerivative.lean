import LatEvolutionScalar
import MeasureStrong

/-! Differentiate represented phases on the resolvent range by dominated
convergence. Commutation with the resolvent gives graph preservation. -/
open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Spectral
open Detector.Generator Detector.Stone
variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : Model X H} {r : X → ℂ} {e : X → ℝ} {K : H → H → Prop}
  {G : ℝ → H ≃ₗᵢ[ℂ] H} {A : ℝ → H →L[ℂ] H}

theorem wave_reg_deriv (P : Reg K 1) (hR : Rep M r P.R)
    (ha : ∀ t : ℝ, Rep M (fun z => wave t (e z)) (A t))
    (he : ∀ x, ∀ᵐ z ∂M.μ x, (1+Complex.I*(e z:ℂ))*r z=1) (u : H) (t : ℝ) :
    HasDerivAt (fun s => A s (P.R u)) (A t (P.R u - u)) t := by
  obtain ⟨C,_,hb⟩ := hR.bound
  let L := fun h : ℝ =>
    ((h:ℂ)⁻¹ • ((A (t+h) - A t) * P.R)) - A t * (P.R - 1)
  have rep (h : ℝ) : Rep M (fun z => waveError (e z) t h (r z)) (L h) :=
    ((((ha (t+h)).sub (ha t)).mul hR).scale (h:ℂ)⁻¹).sub
      ((ha t).mul (hR.sub (Rep.one M)))
  have hl : Tendsto (fun h => ‖L h u‖) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    apply Rep.strong_zero rep u (2 * (C+1))
    · apply Eventually.of_forall
      intro h
      filter_upwards [he u] with z hz
      exact (wave_error_bound _ _ _ _ hz).trans
        (mul_le_mul_of_nonneg_left (add_le_add (hb z) le_rfl) (by norm_num))
    · filter_upwards [he u] with z hz
      exact wave_error_limit _ _ _ hz
  rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_iff_norm_sub_tendsto_zero]
  apply hl.congr
  intro h
  dsimp only [L]
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,← Complex.coe_smul,
    Complex.ofReal_inv]

theorem wave_graph_deriv (hk : AdjGraph K) (P : Reg K 1) (hR : Rep M r P.R)
    (ha : ∀ t : ℝ, Rep M (fun z => wave t (e z)) (A t))
    (he : ∀ x, ∀ᵐ z ∂M.μ x, (1+Complex.I*(e z:ℂ))*r z=1)
    {x y : H} (hxy : K x y) (t : ℝ) :
    K (A t x) (A t y) ∧ HasDerivAt (fun s => A s x) (-Complex.I • A t y) t := by
  let u := x + Complex.I • y
  have hu : P.R u = x := reg_solve hk P hxy
  have hc : A t * P.R = P.R * A t := by
    apply ((ha t).mul hR).unique
    simpa only [mul_comm] using hR.mul (ha t)
  have hx : P.R (A t u) = A t x := by
    rw [← ContinuousLinearMap.mul_apply,← hc,ContinuousLinearMap.mul_apply,hu]
  constructor
  · have hb : P.B (A t u) = A t y := by
      have hh := reg_eq P (A t u)
      rw [hx] at hh
      conv_rhs at hh => rw [show u = x + Complex.I • y from rfl,map_add,map_smul]
      rw [add_right_inj] at hh
      exact smul_right_injective H Complex.I_ne_zero hh
    rw [← hx,← hb]
    exact P.graph _
  · have hd := wave_reg_deriv P hR ha he u t
    simp only [hu] at hd
    simp only [u,sub_add_eq_sub_sub,sub_self,zero_sub,map_neg,map_smul,neg_smul] at hd
    simpa only [neg_smul] using hd

#print axioms wave_reg_deriv
#print axioms wave_graph_deriv
end Detector.Spectral
