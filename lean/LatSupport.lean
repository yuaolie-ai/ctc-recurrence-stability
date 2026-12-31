import LatTruncation

/-! Every open real neighborhood of a graph spectral point has positive
weight for some vector measure. The argument compares bounded resolvent
symbols, including when the ambient energy function is unbounded. -/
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


theorem support_ball (hk : AdjGraph K) (hu : ∀ y, K 0 y → y = 0)
    (P : Reg K 1) (hR : Rep M r P.R)
    (he : ∀ x, ∀ᵐ z ∂M.μ x, (1+Complex.I*(e z:ℂ))*r z=1)
    {t : ℝ} (ht : (t:ℂ) ∈ spec K) {δ : ℝ} (hd : 0 < δ) :
    ∃ x : H, ¬ ∀ᵐ z ∂M.μ x, δ ≤ dist (e z) t := by
  obtain ⟨x,y,hxy,hx,hy⟩ := (approx_iff hk hu _).mp ht δ hd
  let u := x + Complex.I • y
  have hr : P.R u = x := reg_solve hk P hxy
  let c := 1 + Complex.I*(t:ℂ)
  let A := 1 - c • P.R
  have ha : Rep M (fun z => 1 - c * r z) A := (Rep.one M).sub (hR.scale c)
  have hA : A u = Complex.I • (y - (t:ℂ) • x) := by
    change u - c • P.R u = _
    rw [hr]
    unfold u c
    module
  refine ⟨u,fun hgap => ?_⟩
  have hs : ∀ᵐ z ∂M.μ u, ‖(δ:ℂ) * r z‖^2 ≤ ‖1 - c * r z‖^2 := by
    filter_upwards [he u,hgap] with z hz hδ
    have eq : 1 - c * r z = Complex.I * (((e z:ℂ) - (t:ℂ)) * r z) := by
      unfold c
      linear_combination -hz
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [eq,norm_mul,norm_mul,Complex.norm_I,one_mul,norm_mul,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,Complex.norm_real,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_right hδ (norm_nonneg _)
  have hi : Integrable (fun z => ‖1 - c * r z‖^2) (M.μ u) := by
    obtain ⟨C,_,hb⟩ := ha.bound
    refine (integrable_const (C^2)).mono' (ha.meas.norm.pow_const 2).aestronglyMeasurable ?_
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb z) 2
  have hb : ‖((δ:ℂ) • P.R) u‖^2 ≤ ‖A u‖^2 := by
    rw [(hR.scale (δ:ℂ)).integral_sq,ha.integral_sq]
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hi hs
  rw [ContinuousLinearMap.smul_apply,hr,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hd,hx,mul_one,hA,norm_smul,Complex.norm_I,one_mul] at hb
  exact (not_le.mpr hy) ((sq_le_sq₀ hd.le (norm_nonneg _)).mp hb)

#print axioms support_ball
end Detector.Spectral
