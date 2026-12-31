import WaterLevelFloor

/-! A finite active set exists for arbitrary atomic labels, with the
entire residual mass retained in the secular equation. -/
noncomputable section
namespace Detector.Marginal
set_option maxHeartbeats 1500000

theorem water_level_atomic {ι : Type*} (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hs : ∀ I : Finset ι, ∑ i ∈ I, a i ^ 2 ≤ 1)
    (h₂ : ∃ i j, i ≠ j ∧ 0 < a i ∧ 0 < a j)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ J : Finset ι, J.Nonempty ∧
      (let k := (J.card : ℝ)
       let A := ∑ i ∈ J, a i
       let b := 1 - ∑ i ∈ J, a i ^ 2
       let l := waterRoot k A b p
       let θ := l*A/(k*l+p)
       let t := fun i => (a i * (k*l+p)/A-l)/p
       0 < A ∧ 0 ≤ b ∧ 0 < l ∧ 1 ≤ l+p ∧ A^2/(k*l+p)+b/l = 1 ∧
       (∀ i, i ∈ J ↔ θ < a i) ∧ (∀ i ∈ J, 0 < t i) ∧ ∑ i ∈ J, t i = 1) := by
  obtain ⟨i,j,hij,hi,hj⟩ := h₂
  let m := min (a i) (a j)
  have hm : 0 < m := lt_min hi hj
  let d := min (m/2) (m^3/4)
  have hd : 0 < d := lt_min (half_pos hm) (by positivity)
  have hdm : d ≤ m := (min_le_left _ _).trans (half_le_self hm.le)
  obtain ⟨I,hI⟩ := water_finite_tail a hs hd
  have hi' : i ∈ I := hI i (hdm.trans (min_le_left _ _))
  have hj' : j ∈ I := hI j (hdm.trans (min_le_right _ _))
  obtain ⟨J,hsub,hn,hA,hb,hl,hcost,he,hJ,ht,hsum⟩ :=
    water_level I a (fun u _ => ha u) (hs I) ⟨i,hi',j,hj',hij,hi,hj⟩ hp hp'
  have hfloor := water_floor a I J hsub hn hi' hj' hij hm
    (min_le_left _ _) (min_le_right _ _) hp hp' hl hA hb he hJ
  exact ⟨J,hn,hA,hb,hl,hcost,he,fun r =>
    ⟨fun hr => (hJ r (hsub hr)).mp hr,
     fun hr => (hJ r (hI r (hfloor.trans hr.le))).mpr hr⟩,ht,hsum⟩

#print axioms water_level_atomic
end Detector.Marginal
