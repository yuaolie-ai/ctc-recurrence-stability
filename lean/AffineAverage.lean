import BoundedFamily

/-! First coefficient and a sharp second-order remainder at any base
point, including a fixed unitary identification of the endpoints. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000
namespace Detector.General.Affine
open Detector.Generator Detector.General.AnalyticEndpoint Detector.Instability
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : H → H → Prop} {G : P → ℝ → H ≃ₗᵢ[ℂ] H} {J : P →L[ℝ] (H →L[ℂ] H)}
  (hd : Dense {x | ∃ y, K x y})
  (hG : ∀ p, Autonomous (fun x y => K x (y - J p x)) (G p))

def avg (p : P) (T : ℝ) := (average (G p) T (hG p).strong).comp J

include hd hG
theorem quadratic (p v : P) (s T : ℝ) (x : H) :
    ‖(G p T).symm (G (p+s • v) T x) -
      (x + (s:ℂ) • (-Complex.I • avg hG p T v x))‖ ≤
      (|s| * ‖J v‖ * |T|)^2 / 2 * ‖x‖ := by
  have hh := ray_error hd hG p v s 2 x T
  rw [Finset.sum_range_succ,Finset.sum_range_one] at hh
  simpa only [dysonCoeff,pow_zero,one_smul,pow_one,ContinuousLinearMap.smul_apply,
    intervalIntegral.integral_smul,avg,ContinuousLinearMap.comp_apply,average_apply,
    Nat.factorial_two,Nat.cast_ofNat] using hh

theorem endpoint_quadratic (p v : P) (s T : ℝ) (S : H ≃ₗᵢ[ℂ] H) :
    let E := endpoint G S T
    ‖(E (p+s • v) : H →L[ℂ] H) -
      (E p : H →L[ℂ] H).comp (1 + ((s:ℂ)* -Complex.I) • avg hG p T v)‖ ≤
      (|s| * ‖J v‖ * |T|)^2 / 2 := by
  intro E
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply]
  let y := x + ((s:ℂ)* -Complex.I) • avg hG p T v x
  change ‖S (G (p+s • v) T x) - S (G p T y)‖ ≤ _
  rw [← map_sub,LinearIsometryEquiv.norm_map,← (G p T).symm.norm_map
    (G (p+s • v) T x - G p T y),map_sub,LinearIsometryEquiv.symm_apply_apply]
  unfold y
  rw [mul_smul]
  exact quadratic hd hG p v s T x

theorem endpoint_deriv (p v : P) (T : ℝ) (S : H ≃ₗᵢ[ℂ] H) :
    let E := endpoint G S T
    HasDerivAt (fun s : ℝ => (E (p+s • v) : H →L[ℂ] H))
      ((E p : H →L[ℂ] H).comp (-Complex.I • avg hG p T v)) 0 := by
  intro E
  let L := (E p : H →L[ℂ] H).comp (-Complex.I • avg hG p T v)
  have h : (fun s : ℝ => (E (p+s • v) : H →L[ℂ] H) -
      ((E p : H →L[ℂ] H) + s • L)) =O[𝓝 (0:ℝ)] (fun s => s^2) := by
    apply Asymptotics.IsBigO.of_bound ((‖J v‖ * |T|)^2 / 2)
    filter_upwards with s
    have he : (E p : H →L[ℂ] H) + s • L =
        (E p : H →L[ℂ] H).comp (1 + ((s:ℂ)* -Complex.I) • avg hG p T v) := by
      ext x
      simp only [L,ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,← Complex.coe_smul,
        map_add,map_smul,mul_smul]
    rw [he,Real.norm_of_nonneg (sq_nonneg _)]
    exact (endpoint_quadratic hd hG p v s T S).trans_eq (by rw [mul_pow,mul_pow,sq_abs]; ring)
  rw [hasDerivAt_iff_isLittleO]
  simpa only [zero_smul,add_zero,sub_zero,sub_add_eq_sub_sub,pow_one,L] using
    h.trans_isLittleO (Asymptotics.isLittleO_pow_pow (by decide : 1 < 2))

#print axioms quadratic
#print axioms endpoint_quadratic
#print axioms endpoint_deriv
end Detector.General.Affine
