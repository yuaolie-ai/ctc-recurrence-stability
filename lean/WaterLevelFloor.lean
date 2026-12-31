import WaterLevelFinite

/-! Uniform lower bound on the threshold and reduction of an arbitrary
square-summable family to a finite set. No enumeration of atoms is used. -/
noncomputable section
namespace Detector.Marginal
set_option maxHeartbeats 2000000

variable {ι : Type*} (a : ι → ℝ)

theorem water_finite_tail (hs : ∀ I : Finset ι, ∑ i ∈ I, a i^2 ≤ 1)
    {d : ℝ} (hd : 0 < d) : ∃ I : Finset ι, ∀ i, d ≤ a i → i ∈ I := by
  classical
  have hh : Summable (fun i => a i ^ 2) := summable_of_sum_le (fun _ => sq_nonneg _) hs
  obtain ⟨I,hI⟩ := summable_iff_vanishing_norm.mp hh _ (pow_pos hd 2)
  refine ⟨I,fun i hi => ?_⟩
  by_contra hh'
  have ht := hI {i} (by simp [hh'])
  rw [Finset.sum_singleton,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at ht
  exact not_le_of_gt ht (pow_le_pow_left₀ hd.le hi 2)

/-- Two positive atoms bound the threshold from below independently
of the number of retained modes. -/
theorem water_floor (I J : Finset ι) (hsub : J ⊆ I) (hn : J.Nonempty)
    {i j : ι} (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j)
    {m p l : ℝ} (hm : 0 < m) (hi' : m ≤ a i) (hj' : m ≤ a j)
    (hp : 0 < p) (hp' : p ≤ 1) (hl : 0 < l) :
    let k := (J.card : ℝ)
    let A := ∑ r ∈ J, a r
    let b := 1 - ∑ r ∈ J, a r ^ 2
    let s := l*A/(k*l+p)
    0 < A → 0 ≤ b → A^2/(k*l+p)+b/l = 1 →
      (∀ r ∈ I, r ∈ J ↔ s < a r) → min (m/2) (m^3/4) ≤ s := by
  classical
  intro k A b s hA hb he hJ
  have hk : 0 < k := Nat.cast_pos.mpr (Finset.card_pos.mpr hn)
  have hc : 0 < k*l+p := by positivity
  have hpos : 0 < s := div_pos (mul_pos hl hA) hc
  have hθ : s*(k*l+p) = l*A := div_mul_cancel₀ _ hc.ne'
  have hmass : l = b + A*s := by
    have ht : A^2/(k*l+p) = A*s/l := by
      field_simp
      linarith only [congrArg (fun x : ℝ => A*x) hθ]
    rw [ht,← add_div,div_eq_iff hl.ne',one_mul] at he
    linarith only [he]
  by_cases h : m/2 ≤ s
  · exact (min_le_left _ _).trans h
  have hiJ := (hJ i hi).mpr (by linarith only [h,hm,hi'])
  have hjJ := (hJ j hj).mpr (by linarith only [h,hm,hj'])
  have hact (r : ι) (hr : r ∈ J) : s < a r := (hJ r (hsub hr)).mp hr
  let D := ∑ r ∈ J, (a r-s)
  have hd : m/2 ≤ D := by
    refine le_trans (b := a i-s) (by linarith only [hi',h]) ?_
    exact Finset.single_le_sum (f := fun r => a r-s)
      (fun r hr => sub_nonneg.mpr (hact r hr).le) hiJ
  have hd0 : 0 < D := (half_pos hm).trans_le hd
  have hpair (r : ι) (hr : r ∈ J) : a r ≤ A-m := by
    obtain ⟨u,huj,hru,hu⟩ : ∃ u ∈ J, u ≠ r ∧ m ≤ a u := by
      by_cases hr' : r = i
      · subst r
        exact ⟨j,hjJ,hij.symm,hj'⟩
      exact ⟨i,hiJ,Ne.symm hr',hi'⟩
    have hu' : m ≤ ∑ v ∈ J.erase r, a v := hu.trans (Finset.single_le_sum
      (fun v hv => hpos.le.trans (hact v (Finset.mem_of_mem_erase hv)).le)
      (Finset.mem_erase.mpr ⟨hru,huj⟩))
    unfold A
    rw [← Finset.sum_erase_add _ _ hr]
    linarith only [hu']
  have hD : l*D = p*s := by
    have he' : D = A-k*s := by
      unfold D
      rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    rw [he']
    linarith only [hθ]
  have hAD : A*D ≤ p := by
    apply le_of_mul_le_mul_right _ hpos
    calc
      A*D*s = A*s*D := by ring
      _ ≤ l*D := mul_le_mul_of_nonneg_right (by linarith only [hmass,hb]) hd0.le
      _ = p*s := hD
  have hsum : 1-l = ∑ r ∈ J, a r*(a r-s) := by
    simp only [mul_sub,← pow_two,Finset.sum_sub_distrib,← Finset.sum_mul]
    unfold b A at hmass
    linarith only [hmass]
  have hbound : 1-l ≤ (A-m)*D := by
    rw [hsum]
    unfold D
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun r hr => mul_le_mul_of_nonneg_right (hpair r hr)
      (sub_nonneg.mpr (hact r hr).le))
  have hlow : m*D ≤ l := by linarith only [hbound,hAD,hp']
  apply (min_le_right _ _).trans
  calc
    m^3/4 = m*(m/2)*(m/2) := by ring
    _ ≤ m*D*D := mul_le_mul (mul_le_mul_of_nonneg_left hd hm.le) hd (half_pos hm).le
      (mul_pos hm hd0).le
    _ ≤ l*D := mul_le_mul_of_nonneg_right hlow hd0.le
    _ = p*s := hD
    _ ≤ s := mul_le_of_le_one_left hpos.le hp'

#print axioms water_finite_tail
#print axioms water_floor
end Detector.Marginal
