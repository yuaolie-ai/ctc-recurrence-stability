import DirectBound

/-! Comparison of the two limits for the same concrete propagator.
The small one-period change follows from the Dyson sum alone. The jump
in the distance to the fixed set is conditional on spectral continuation. -/
open Filter Topology Asymptotics
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H]

theorem unit_input_estimate [CompleteSpace H] {A c T : ℝ} (hA : 0 ≤ A) (hc : |c| ≤ 1)
    (D : ParticleData H (A*|c|)) {U : H ≃ₗᵢ[ℂ] H}
    (hU : D.IsEvolution T U) {ψ : H} (hψ : ‖ψ‖ = 1) (hP : D.P 0 ψ = ψ) :
    ‖U ψ - ψ‖ ≤ (∑' n, majorant (A*|T|) 0 n) * |c| := by
  have hn := mul_nonneg hA (abs_nonneg T)
  have hm := (majorant_summable (A*|T|) 0 hn).hasSum
  apply ((hU.forward hP).sub (hasSum_ite_eq (0:ℕ) ψ)).norm_le_of_bounded (hm.mul_right |c|)
  intro n
  by_cases hz : n = 0
  · subst n
    simpa [ParticleData.coeff] using mul_nonneg (majorant_nonneg hn 0 0) (abs_nonneg c)
  rw [if_neg hz, sub_zero]
  apply (D.coeff_bound hP 0 n T).trans
  rw [hψ,mul_one,sub_zero,mul_right_comm A,majorant_scale (A*|T|)]
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (abs_nonneg _) hc hz)
    (majorant_nonneg hn 0 n)

/-- No spectral assumption is used for this operator-vector estimate. -/
theorem dyson_input_limit (d : Boson.Profile) (q : ℕ) (T : ℝ)
    (W : ℝ → Joint Boson.F ≃ₗᵢ[ℂ] Joint Boson.F)
    (hW : ∀ c, (d.field.particle c q).IsEvolution T (W c)) :
    let ψ := (d.field.probe 0 q).e
    ((fun c => W c ψ - ψ) =O[𝓝 (0:ℝ)] (fun c => c)) ∧
      Tendsto (fun c => W c ψ) (𝓝 (0:ℝ)) (𝓝 ψ) := by
  let ψ := (d.field.probe 0 q).e
  have hO : (fun c => W c ψ - ψ) =O[𝓝 (0:ℝ)] (fun c => c) := by
    apply IsBigO.of_bound (∑' n, majorant (2*d.G*|T|) 0 n)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with c hc
    have ht : |c| < 1 := by simpa [Metric.mem_ball,Real.dist_eq] using hc
    rw [Real.norm_eq_abs]
    exact unit_input_estimate (mul_nonneg (by norm_num) d.field.nonneg) ht.le
      (d.field.particle c q) (hW c) (d.field.probe 0 q).en (d.field.probe 0 q).e0
  refine ⟨hO,?_⟩
  have hh : Tendsto (fun c => W c ψ - ψ) (𝓝 (0:ℝ)) (𝓝 0) :=
    hO.trans_tendsto (tendsto_id (x := 𝓝 (0:ℝ)))
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_eq_norm]
  simpa only [norm_zero] using hh.norm

omit [NormedSpace ℝ H] in
theorem discontinuity {ψ : H} {W : ℝ → H ≃ₗᵢ[ℂ] H}
    (hzero : gap ψ (W 0) = 0) (hlaw : GapLaw ψ W) :
    ¬ContinuousAt (fun c => gap ψ (W c)) (0:ℝ) := by
  intro hc
  have hh : Tendsto (fun c => gap ψ (W c)) (𝓝[≠] (0:ℝ)) (𝓝 (gap ψ (W 0))) :=
    hc.continuousWithinAt
  have he := tendsto_nhds_unique hh hlaw.2.2
  linarith

#print axioms unit_input_estimate
#print axioms dyson_input_limit
#print axioms discontinuity
end Detector.Return

namespace Detector.Boson.Smear
open Detector.Return

/-- For the actual compact-time vacuum input. The premise on the final
implication is the analytic continuation statement in Sec. 4.7. -/
theorem two_limits {T a : ℝ} {q : ℕ} (p : Smear a)
    (hT : 0 < T) (hq : 0 < q) (ha : 0 < a) (haq : a < T/(4*q)) :
    let d := p.modes hT referenceAxis_unit
    let ψ := (d.field.probe 0 q).e
    ∃ W : ℝ → (Joint F ≃ₗᵢ[ℂ] Joint F),
      (∀ c, (d.field.particle c q).IsEvolution T (W c)) ∧
      Tendsto (fun c => W c ψ) (𝓝 (0:ℝ)) (𝓝 ψ) ∧ gap ψ (W 0) = 0 ∧
      (∀ β : Joint F, ‖β‖ = 1 → ⟪ψ,β⟫ = 0 →
        Continuation T ((-1 : ℂ)^q) (Resonant.block (Real.sqrt (d.weight q)) ψ β) W →
        GapLaw ψ W ∧ ¬ContinuousAt (fun c => gap ψ (W c)) (0:ℝ)) := by
  obtain ⟨W,hW,_,_,_,hz,hc⟩ := p.theorem41_and_42 hT hq ha haq
  exact ⟨W,hW,(dyson_input_limit _ q T W hW).2,hz,fun β hβ hp hk =>
    ⟨hc β hβ hp hk,discontinuity hz (hc β hβ hp hk)⟩⟩

#print axioms two_limits
end Detector.Boson.Smear
