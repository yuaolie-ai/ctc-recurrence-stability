import CompactTime

/-! Explicit normalization of a smooth compact detector profile. -/
open MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace Detector.Boson

private def flatPower (n : ℕ) (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else s⁻¹ ^ n * Real.exp (-s⁻¹)

private theorem flatPower_limit (n : ℕ) : Tendsto (flatPower n) (𝓝 0) (𝓝 0) := by
  unfold flatPower
  refine tendsto_const_nhds.if ?_
  simp only [not_le]
  exact (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp tendsto_inv_nhdsGT_zero

private theorem flatPower_deriv (n : ℕ) (s : ℝ) :
    HasDerivAt (flatPower n) (flatPower (n+2) s - n * flatPower (n+1) s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · simp only [flatPower,if_pos hs.le,mul_zero,sub_zero]
    refine (hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hs] with t ht
    simp [flatPower,ht.le]
  · rw [hasDerivAt_iff_tendsto_slope]
    simp only [flatPower,if_pos le_rfl,mul_zero,sub_zero]
    refine ((flatPower_limit (n+1)).mono_left inf_le_left).congr fun x => ?_
    simp [slope_def_field,flatPower,pow_succ,div_eq_mul_inv]
    split <;> ring
  · have hi := hasDerivAt_inv hs.ne'
    have hd := (hi.pow n).mul hi.neg.exp
    convert hd.congr_of_eventuallyEq _ using 1
    · cases n <;> simp [flatPower,hs.not_le,pow_succ,← inv_pow] <;> ring
    · filter_upwards [lt_mem_nhds hs] with t ht
      simp [flatPower,ht.not_le]

private theorem flatPower_smooth (n : ℕ) : ContDiff ℝ ∞ (flatPower n) := by
  apply contDiff_infty.mpr
  intro m
  induction m generalizing n with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (flatPower_deriv n x).continuousAt
  | succ m ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun x => (flatPower_deriv n x).differentiableAt,by simp,?_⟩
    rw [funext fun x => (flatPower_deriv n x).deriv]
    exact (ih _).sub (contDiff_const.mul (ih _))

theorem smear_exists {a : ℝ} (ha : 0 < a) : Nonempty (Smear a) := by
  let q : Space → ℝ := fun x => flatPower 0 (a^2 - ‖x‖^2)
  have hs : ContDiff ℝ ∞ q := (flatPower_smooth 0).comp
    (contDiff_const.sub (contDiff_id.norm_sq ℝ))
  have hq (x : Space) (hx : q x ≠ 0) : ‖x‖ ≤ a := by
    by_contra! hn
    exact hx (by simp only [q,flatPower,if_pos (show a^2 - ‖x‖^2 ≤ 0 by nlinarith)])
  have hc : HasCompactSupport q :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) a)
      (fun x hx => by simpa [Metric.mem_closedBall] using hq x hx)
  have hp : 0 ≤ q := by
    intro x
    unfold q flatPower
    split <;> simp [Real.exp_pos,le_of_lt]
  have hz : q 0 ≠ 0 := by simp [q,flatPower,not_le.mpr (sq_pos_of_pos ha)]
  have hi : 0 < ∫ x, q x :=
    hs.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc hp hz
  refine ⟨⟨fun x => q x / ∫ y, q y, hs.div_const _,
    hc.comp_left (g := fun z => z / ∫ y, q y) (zero_div _),
    fun x => div_nonneg (hp x) hi.le, ?_, ?_, ?_⟩⟩
  · rw [integral_div,div_self hi.ne']
  · exact fun x hx => hq x (fun h => hx (by simp [h]))
  · intro U x
    simp only [q,U.norm_map]

#print axioms smear_exists
end Detector.Boson
end
