import OptimalSchedule
import OptimalCertificate
import InvariantCap
import PhaseRigid

/-! Single positive phase atom, including continuous weight orthogonal to it. -/
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
namespace Detector.Marginal
open Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type*} (b : HilbertBasis ι ℂ H)
  {U V : H ≃ₗᵢ[ℂ] H} {ψ : H} {p : ℝ} {z i : ℂ}

theorem one_level (a : ℂ → ℝ) (i : ℂ) (p : ℝ) :
    level a {i} p = ((1-p) + Real.sqrt ((1-p)^2 + 4*p*(1-a i^2))) / 2 := by
  simp only [level,mass,residualMass,waterRoot,Finset.card_singleton,
    Finset.sum_singleton,Nat.cast_one,one_mul,mul_one,add_sub_cancel]

theorem one_cost (a : ℂ → ℝ) (i : ℂ) (p : ℝ) :
    level a {i} p + p - 1 =
      (Real.sqrt ((1-p)^2 + 4*p*(1-a i^2)) - (1-p)) / 2 := by
  rw [one_level]
  ring

theorem one_share {a : ℂ → ℝ} (hp : 0 < p) (ha : 0 < a i) :
    share a {i} p i = 1 := by
  simp only [share,mass,Finset.card_singleton,Finset.sum_singleton,Nat.cast_one,one_mul]
  rw [mul_div_cancel_left₀ _ ha.ne',add_sub_cancel_left,div_self hp.ne']

theorem one_active (hψ : ‖ψ‖ = 1) (hp : 0 < p) (hq : p ≤ 1)
    (ha : 0 < atom U ψ i) (ho : ∀ j, j ≠ i → atom U ψ j = 0)
    (hnd : p ≠ 1 ∨ atom U ψ i ≠ 1) :
    Active (atom U ψ) {i} p := by
  let a := atom U ψ
  let l := level a {i} p
  have h1 : a i ^ 2 ≤ 1 := by simpa using atom_bessel U ψ {i} hψ
  have h2 : 0 ≤ 1 - a i ^ 2 := sub_nonneg.mpr h1
  have h3 : 0 ≤ 1-p := sub_nonneg.mpr hq
  have hl : l = ((1-p) + Real.sqrt ((1-p)^2 + 4*p*(1-a i^2))) / 2 := one_level a i p
  have hb : 1-p ≤ l := by
    have hs := Real.sqrt_le_sqrt (show (1-p)^2 ≤ (1-p)^2 + 4*p*(1-a i^2)
      from le_add_of_nonneg_right (by positivity))
    rw [Real.sqrt_sq h3] at hs
    linarith only [hs,hl]
  have hl' : 0 < l := by
    rcases hnd with h|h
    · exact (sub_pos.mpr (lt_of_le_of_ne hq h)).trans_le hb
    have hx : 0 < 1-a i^2 := by
      apply lt_of_le_of_ne h2
      intro hh
      apply h
      exact (sq_eq_sq₀ ha.le zero_le_one).mp (by change a i ^ 2 = _; linarith)
    rw [hl]
    positivity
  have ht : threshold a {i} p = l * a i / (l + p) := by
    simp only [threshold,mass,Finset.card_singleton,Finset.sum_singleton,Nat.cast_one,one_mul,l]
  have hshare : share a {i} p i = 1 := one_share hp ha
  change Active a {i} p
  refine ⟨Finset.singleton_nonempty _,?_,?_,hl',?_,?_,?_,?_,?_⟩
  · simpa only [mass,Finset.sum_singleton] using ha
  · simpa only [residualMass,Finset.sum_singleton] using h2
  · change 1 ≤ l+p
    linarith only [hb]
  · apply (water_root (by simp) (show 0 ≤ residualMass a {i} by
      simpa only [residualMass,Finset.sum_singleton] using h2) hp hl').mpr
    rfl
  · intro j
    rw [ht,Finset.mem_singleton]
    by_cases h : j = i
    · subst j
      exact iff_of_true rfl ((div_lt_iff₀ (add_pos hl' hp)).mpr
        (by nlinarith only [mul_pos (show 0 < a i from ha) hp]))
    · have hh : 0 < l * a i / (l + p) := div_pos (mul_pos hl' ha) (add_pos hl' hp)
      rw [show a j = 0 from ho _ h]
      exact iff_of_false h (not_lt.mpr hh.le)
  · intro j hj
    rw [Finset.mem_singleton.mp hj,hshare]
    exact zero_lt_one
  · rwa [Finset.sum_singleton]

#print axioms one_level
#print axioms one_cost
#print axioms one_share
#print axioms one_active
end Detector.Marginal
