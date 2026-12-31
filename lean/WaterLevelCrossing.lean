import WaterLevel

/-! The water level is a positive zero of a continuous, piecewise
polynomial function. The case of unit atomic mass needs care: zero
itself is then a spurious solution of the auxiliary equation. -/
open Filter Topology
noncomputable section
namespace Detector.Marginal
set_option maxHeartbeats 1700000

variable {ι : Type*} (I : Finset ι) (a : ι → ℝ)

def waterExcess (s : ℝ) : ℝ := ∑ i ∈ I, max (a i - s) 0
def waterMass (s : ℝ) : ℝ := 1 - ∑ i ∈ I, a i * max (a i - s) 0

theorem excess_square (ha : ∀ i ∈ I, 0 ≤ a i)
    (h₂ : ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ 0 < a i ∧ 0 < a j) :
    ∑ i ∈ I, a i ^ 2 < (∑ i ∈ I, a i)^2 := by
  classical
  obtain ⟨i,hi,j,hj,hij,hpos,hpos'⟩ := h₂
  have hz : a i < ∑ r ∈ I, a r := by
    have hh := Finset.single_le_sum
      (fun r hr => ha r (Finset.mem_of_mem_erase hr))
      (Finset.mem_erase.mpr ⟨Ne.symm hij,hj⟩ : j ∈ I.erase i)
    rw [← Finset.sum_erase_add _ _ hi]
    exact lt_add_of_pos_left _ (hpos'.trans_le hh)
  rw [pow_two,Finset.sum_mul]
  apply Finset.sum_lt_sum
  · intro r hr
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum ha hr) (ha r hr)
  exact ⟨i,hi,by rw [pow_two]; exact mul_lt_mul_of_pos_left hz hpos⟩

theorem water_continuous : Continuous (waterExcess I a) ∧ Continuous (waterMass I a) := by
  unfold waterExcess waterMass
  constructor <;> fun_prop

theorem water_zero (ha : ∀ i ∈ I, 0 ≤ a i) :
    waterExcess I a 0 = ∑ i ∈ I, a i ∧ waterMass I a 0 = 1 - ∑ i ∈ I, a i^2 := by
  constructor
  · exact Finset.sum_congr rfl (fun i hi => by rw [sub_zero,max_eq_left (ha i hi)])
  · unfold waterMass
    congr 1
    exact Finset.sum_congr rfl (fun i hi => by rw [sub_zero,max_eq_left (ha i hi),pow_two])

theorem water_mass_lower (hs : ∑ i ∈ I, a i ^ 2 ≤ 1) (s : ℝ) :
    s * waterExcess I a s ≤ waterMass I a s := by
  unfold waterMass waterExcess
  rw [le_sub_iff_add_le, Finset.mul_sum,← Finset.sum_add_distrib]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hs
  dsimp only
  rcases le_total 0 (a i-s) with hi|hi
  · rw [max_eq_left hi]
    nlinarith only [sq_nonneg s]
  rw [max_eq_right hi,mul_zero,mul_zero,zero_add]
  exact sq_nonneg _

theorem water_crossing (ha : ∀ i ∈ I, 0 ≤ a i) (hs : ∑ i ∈ I, a i ^ 2 ≤ 1)
    (h₂ : ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ 0 < a i ∧ 0 < a j)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ s : ℝ, 0 < s ∧ waterMass I a s * waterExcess I a s = p*s := by
  let f := fun s => waterMass I a s * waterExcess I a s - p*s
  obtain ⟨hc,hd⟩ := water_continuous I a
  have hf : Continuous f := (hd.mul hc).sub (continuous_const.mul continuous_id)
  obtain ⟨he,hm⟩ := water_zero I a ha
  have hstart : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < f s := by
    rcases hs.eq_or_lt with hrs | hrs
    · have hA : 1 < waterExcess I a 0 := by
        rw [he]
        have h := excess_square I a ha h₂
        rw [hrs] at h
        nlinarith only [h, Finset.sum_nonneg ha]
      have hw := (hc.continuousAt.eventually (lt_mem_nhds hA)).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
      filter_upwards [hw,self_mem_nhdsWithin] with s hs' hpos
      change 1 < waterExcess I a s at hs'
      change 0 < s at hpos
      apply sub_pos.mpr
      have hD := water_mass_lower I a hs s
      calc
        p*s ≤ 1*s := mul_le_mul_of_nonneg_right hp' hpos.le
        _ < waterExcess I a s*s := mul_lt_mul_of_pos_right hs' hpos
        _ = s*waterExcess I a s := mul_comm _ _
        _ ≤ waterMass I a s := hD
        _ < waterMass I a s * waterExcess I a s :=
          lt_mul_of_one_lt_right ((mul_pos hpos (zero_lt_one.trans hs')).trans_le hD) hs'
    · obtain ⟨i,hi,_,_,_,hpos,_⟩ := h₂
      have hz : 0 < f 0 := by
        simp only [f,hm,he,mul_zero,sub_zero]
        exact mul_pos (sub_pos.mpr hrs) (hpos.trans_le (Finset.single_le_sum ha hi))
      exact (hf.continuousAt.eventually (lt_mem_nhds hz)).filter_mono nhdsWithin_le_nhds
  have hstop : f 1 ≤ 0 := by
    have hz : waterExcess I a 1 = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hu := (Finset.single_le_sum (fun j (_ : j ∈ I) => sq_nonneg (a j)) hi).trans hs
      exact max_eq_right (by nlinarith only [hu])
    simp only [f,hz,mul_zero,mul_one,zero_sub,neg_nonpos]
    exact hp.le
  have ev : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r < 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with r hr hr'
    exact ⟨hr,hr'⟩
  obtain ⟨r,hr,hr0,hr1⟩ := (hstart.and ev).exists
  obtain ⟨s,hmem,heq⟩ := intermediate_value_Icc' (show r ≤ 1 from le_of_lt hr1)
    hf.continuousOn (show 0 ∈ Set.Icc (f 1) (f r) from ⟨hstop,hr.le⟩)
  exact ⟨s,lt_of_lt_of_le hr0 hmem.1,sub_eq_zero.mp heq⟩

#print axioms excess_square
#print axioms water_continuous
#print axioms water_zero
#print axioms water_mass_lower
#print axioms water_crossing
end Detector.Marginal
