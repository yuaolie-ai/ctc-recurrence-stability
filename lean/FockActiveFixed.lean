import FockActive

/-! Away from zero program probability both resonant phases are active.
The required coupling neighbourhood may shrink as the lower bound on
program probability tends to zero. -/
open Filter Topology
noncomputable section
namespace Detector.Marginal
open Detector.Return
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 170000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ψ : H} {U : H ≃ₗᵢ[ℂ] H} {p p₀ : ℝ} {J : Finset ℂ} {i j : ℂ}

/-- A single active atom would carry all the probability. The threshold
would then force a large enough gap between the first two amplitudes to
violate Bessel's inequality. -/
theorem exclude_one (hψ : ‖ψ‖ = 1) (h₀ : 0 < p₀) (hp : p₀ ≤ p)
    (hij : i ≠ j) (hi : (Real.sqrt (1+(1+p₀)^2))⁻¹ < atom U ψ i)
    (hj : (Real.sqrt (1+(1+p₀)^2))⁻¹ < atom U ψ j)
    (h : Active (atom U ψ) J p) : J.card ≠ 1 := by
  classical
  intro hcard
  obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp hcard
  obtain ⟨y,hyx,hy⟩ : ∃ y, y ≠ x ∧ (Real.sqrt (1+(1+p₀)^2))⁻¹ < atom U ψ y := by
    by_cases he : i = x
    · subst x
      exact ⟨j,hij.symm,hj⟩
    exact ⟨i,he,hi⟩
  let s := threshold (atom U ψ) {x} p
  have hy' : atom U ψ y ≤ s := le_of_not_gt fun he =>
    hyx (Finset.mem_singleton.mp ((h.test y).mpr he))
  have hx : s < atom U ψ x := (h.test x).mp (Finset.mem_singleton_self x)
  have hs : 0 < s := h.strict (h₀.trans_le hp)
  have hmass := h.balance (h₀.trans_le hp)
  rw [Finset.sum_singleton] at hmass
  have hl : level (atom U ψ) {x} p ≤ 1 := by
    rw [← hmass]
    exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr hx.le) (norm_nonneg _))
  have ht := h.total
  rw [Finset.sum_singleton] at ht
  have hpay := h.pay (h₀.trans_le hp) x
  rw [ht,one_mul] at hpay
  have hgap : (1+p₀)*atom U ψ y ≤ atom U ψ x := by
    have hps : p₀*s ≤ atom U ψ x-s := calc
      p₀*s ≤ p*s := mul_le_mul_of_nonneg_right hp hs.le
      _ = level (atom U ψ) {x} p * (atom U ψ x-s) := hpay
      _ ≤ atom U ψ x-s := mul_le_of_le_one_left (sub_nonneg.mpr hx.le) hl
    apply (mul_le_mul_of_nonneg_left hy' (show 0 ≤ 1+p₀ by positivity)).trans
    linarith only [hps]
  have hsum := atom_bessel U ψ {y,x} hψ
  rw [Finset.sum_insert (by simpa using hyx : y ∉ ({x} : Finset ℂ)),Finset.sum_singleton] at hsum
  have hsq := pow_le_pow_left₀ (mul_nonneg (show 0 ≤ 1+p₀ by positivity)
    (show 0 ≤ atom U ψ y from norm_nonneg _)) hgap 2
  have hupper : (1+(1+p₀)^2) * (atom U ψ y)^2 ≤ 1 := by
    linarith only [hsq,hsum]
  have hd : 0 < 1+(1+p₀)^2 := by positivity
  have hlow : 1 < Real.sqrt (1+(1+p₀)^2) * atom U ψ y := by
    rw [← one_div,div_lt_iff₀ (Real.sqrt_pos.mpr hd),mul_comm] at hy
    exact hy
  have hh := pow_lt_pow_left₀ hlow zero_le_one (by decide : 2 ≠ 0)
  rw [one_pow,mul_pow,Real.sq_sqrt hd.le] at hh
  exact not_le_of_gt hh hupper

open Detector.Boson Detector.Boson.Graph Detector.Boson.Smear

theorem fock_active_two {T a : ℝ} {q : ℕ} (f : Smear a)
    (hT : 0 < T) (hq : 0 < q) (ha : 0 < a) (haq : a < T/(4*q))
    (h₀ : 0 < p₀) :
    let d := f.modes hT referenceAxis_unit
    let ψ := (d.field.probe 0 q).e
    let U := fun c => group d q hT c T
    ∀ᶠ c in 𝓝[≠] (0:ℝ), ∀ p : ℝ, p₀ ≤ p → p ≤ 1 →
      ∃ J, Active (atom (U c) ψ) J p ∧ (-1:ℂ)^q ∉ J ∧ J.card = 2 := by
  intro d ψ U
  have hn := (d.field.probe 0 q).en
  obtain ⟨W,hW,_,_,hr,_,_⟩ := f.theorem41_and_42 hT hq ha haq
  obtain ⟨β,hβ,ho,hc⟩ := physical_continuation d q hT hq (Real.sqrt_pos.mp hr) hW
  have hp : (-1:ℂ)^q ≠ 0 := by simp
  have hu (c : ℝ) (x : Joint F) : U c x = (-1:ℂ)^q • W c x :=
    period_all d q hT c (hW c) x
  have hd : (Real.sqrt (1+(1+p₀)^2))⁻¹ < (Real.sqrt 2)⁻¹ := by
    rw [← one_div, ← one_div (Real.sqrt 2)]
    apply one_div_lt_one_div_of_lt (by positivity : 0 < Real.sqrt 2)
    exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
  filter_upwards [fock_active f hT hq ha haq,
    branch_atoms hT hr hp hp hn hβ ho hc hu ((-1:ℂ)^q) hd] with c h hh
  obtain ⟨i,j,hij,hi,hj,_,_⟩ := hh
  intro p hpp h1
  obtain ⟨J,hJ,hfree,hcard⟩ := h p (h₀.trans_le hpp) h1
  have hne := exclude_one hn h₀ hpp hij hi hj hJ
  have hpos := Finset.card_pos.mpr hJ.ne
  exact ⟨J,hJ,hfree,by omega⟩

#print axioms exclude_one
#print axioms fock_active_two
end Detector.Marginal
