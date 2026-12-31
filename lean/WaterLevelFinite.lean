import WaterLevelCrossing

/-! Recover the active atoms, normalized weights and secular root from
the positive crossing. Equality at the threshold selects an inactive atom. -/
noncomputable section
namespace Detector.Marginal
set_option maxHeartbeats 1900000

variable {ι : Type*} (I : Finset ι) (a : ι → ℝ)

theorem water_level (ha : ∀ i ∈ I, 0 ≤ a i) (hs : ∑ i ∈ I, a i ^ 2 ≤ 1)
    (h₂ : ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ 0 < a i ∧ 0 < a j)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ J : Finset ι, J ⊆ I ∧ J.Nonempty ∧
      (let k := (J.card : ℝ)
       let A := ∑ i ∈ J, a i
       let b := 1 - ∑ i ∈ J, a i ^ 2
       let l := waterRoot k A b p
       let θ := l*A/(k*l+p)
       let t := fun i => (a i * (k*l+p)/A-l)/p
       0 < A ∧ 0 ≤ b ∧ 0 < l ∧ 1 ≤ l+p ∧ A^2/(k*l+p)+b/l = 1 ∧
       (∀ i ∈ I, i ∈ J ↔ θ < a i) ∧ (∀ i ∈ J, 0 < t i) ∧ ∑ i ∈ J, t i = 1) := by
  classical
  obtain ⟨s,hs0,he⟩ := water_crossing I a ha hs h₂ hp hp'
  let J := I.filter fun i => s < a i
  let k : ℝ := J.card
  let A := ∑ i ∈ J, a i
  let b := 1 - ∑ i ∈ J, a i ^ 2
  let l := waterMass I a s
  let D := waterExcess I a s
  change l*D = p*s at he
  have hd0 : 0 < D := by
    have hn : 0 ≤ D := Finset.sum_nonneg fun _ _ => le_max_right _ _
    exact hn.lt_of_ne fun hz => by rw [← hz,mul_zero] at he; exact (mul_pos hp hs0).ne he
  have hl : 0 < l := pos_of_mul_pos_left (he.symm ▸ mul_pos hp hs0 : 0 < l*D) hd0.le
  have hsub : J ⊆ I := Finset.filter_subset _ _
  have hj (i : ι) (hi : i ∈ I) : i ∈ J ↔ s < a i := by simp [J,hi]
  have hj' (i : ι) (hi : i ∈ J) : s < a i := (Finset.mem_filter.mp hi).2
  have hd : D = ∑ i ∈ J, (a i-s) := by
    unfold D waterExcess J
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    split
    · exact max_eq_left (by linarith)
    exact max_eq_right (by linarith)
  have hm : 1-l = ∑ i ∈ J, a i * (a i-s) := by
    unfold l waterMass J
    rw [sub_sub_cancel,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    split
    · rw [max_eq_left (by linarith : 0 ≤ a i-s)]
    rw [max_eq_right (by linarith : a i-s ≤ 0),mul_zero]
  have hn : J.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at hd
    exact hd0.ne' hd
  have hk : 0 < k := Nat.cast_pos.mpr (Finset.card_pos.mpr hn)
  have ha' (i : ι) (hi : i ∈ J) : 0 ≤ a i := ha _ (hsub hi)
  have hA : 0 < A := Finset.sum_pos (fun i hi => hs0.trans (hj' i hi)) hn
  have hb : 0 ≤ b := sub_nonneg.mpr
    ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => sq_nonneg (a i))).trans hs)
  have hd' : D = A-k*s := by
    rw [hd,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  have hm' : l = b + A*s := by
    simp only [mul_sub,← pow_two,Finset.sum_sub_distrib,← Finset.sum_mul] at hm
    unfold b A
    linarith only [hm]
  have hcost : 1 ≤ l+p := by
    have hbound : 1-l ≤ A*D := by
      rw [hm,hd,Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
        (Finset.single_le_sum ha' hi) (sub_nonneg.mpr (hj' i hi).le)
    have hAD : A*D ≤ p := by
      apply le_of_mul_le_mul_right _ hs0
      calc
        A*D*s = A*s*D := by ring
        _ ≤ l*D := mul_le_mul_of_nonneg_right (by linarith only [hm',hb]) hd0.le
        _ = p*s := he
    linarith only [hbound,hAD]
  have hc : 0 < k*l+p := by positivity
  have hsA : l*A = s*(k*l+p) := by
    rw [hd'] at he
    linarith only [he]
  have hθ : l*A/(k*l+p) = s := (div_eq_iff hc.ne').mpr hsA
  have hroot : A^2/(k*l+p)+b/l = 1 := by
    have ht : A^2/(k*l+p) = A*s/l := by
      field_simp
      linarith only [congrArg (fun x : ℝ => A*x) hsA]
    rw [ht,← add_div,div_eq_iff hl.ne',one_mul]
    linarith only [hm']
  have hq := (water_root hk hb hp hl).mp hroot
  refine ⟨J,hsub,hn,?_⟩
  dsimp only
  rw [← hq,hθ]
  refine ⟨hA,hb,hl,hcost,hroot,hj,?_,?_⟩
  · intro i hi
    apply div_pos _ hp
    apply sub_pos.mpr
    rw [lt_div_iff₀ hA,hsA]
    exact mul_lt_mul_of_pos_right (hj' i hi) hc
  · rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.sum_div,
      ← Finset.sum_mul,Finset.sum_const,nsmul_eq_mul]
    change (A*(k*l+p)/A-k*l)/p = 1
    field_simp

#print axioms water_level
end Detector.Marginal
