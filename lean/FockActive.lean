import OptimalSchedule
import FockAtoms

/-! In the weak-coupling regime the active set can only use the
two resonant phase atoms. This bound is uniform down to arbitrarily
small positive program probabilities. -/
open Filter Topology
noncomputable section
namespace Detector.Marginal
open Detector.Return
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 170000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ψ : H} {U : H ≃ₗᵢ[ℂ] H} {p : ℝ} {J : Finset ℂ} {i j : ℂ}

theorem active_pair (hψ : ‖ψ‖ = 1) (hp : 0 < p) (hp' : p ≤ 1)
    (hij : i ≠ j) (hi : 0.707 < atom U ψ i) (hj : 0.707 < atom U ψ j)
    (h : Active (atom U ψ) J p) : J ⊆ {i,j} := by
  classical
  let I := insert i (insert j J)
  have hsub : J ⊆ I := fun _ hr => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr)
  have hi' : i ∈ I := Finset.mem_insert_self _ _
  have hj' : j ∈ I := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hf : min (0.707/2:ℝ) (0.707^3/4) ≤ threshold (atom U ψ) J p :=
    water_floor (atom U ψ) I J hsub h.ne hi' hj' hij (by norm_num : (0:ℝ) < 0.707)
      hi.le hj.le hp hp' h.root h.pos h.rem h.eqn (fun r _ => h.test r)
  intro r hr
  by_contra hne
  have hsmall : (0.08:ℝ) < atom U ψ r := lt_of_le_of_lt
    ((show (0.08:ℝ) ≤ min (0.707/2) (0.707^3/4) by norm_num).trans hf) ((h.test r).mp hr)
  have hb := atom_bessel U ψ {r,i,j} hψ
  rw [Finset.sum_insert hne,Finset.sum_insert (by simpa using hij : i ∉ ({j} : Finset ℂ)),
    Finset.sum_singleton] at hb
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.707) hi.le 2
  have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.707) hj.le 2
  have h₃ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.08) hsmall.le 2
  linarith only [hb,h₁,h₂,h₃]

open Detector.Boson Detector.Boson.Graph Detector.Boson.Smear
theorem fock_active {T a : ℝ} {q : ℕ} (f : Smear a)
    (hT : 0 < T) (hq : 0 < q) (ha : 0 < a) (haq : a < T/(4*q)) :
    let d := f.modes hT referenceAxis_unit
    let ψ := (d.field.probe 0 q).e
    let U := fun c => group d q hT c T
    ∀ᶠ c in 𝓝[≠] (0:ℝ), ∀ p : ℝ, 0 < p → p ≤ 1 →
      ∃ J, Active (atom (U c) ψ) J p ∧ (-1:ℂ)^q ∉ J ∧ J.card ≤ 2 := by
  intro d ψ U
  have hn : ‖ψ‖ = 1 := (d.field.probe 0 q).en
  filter_upwards [fock_atoms f hT hq ha haq] with c hc
  obtain ⟨i,j,hij,hi,hj,hi',hj'⟩ := hc
  intro p hp hp'
  obtain ⟨J,h⟩ := active_exists (U := U c) hn hp hp' ⟨i,j,hij,
    lt_trans (by norm_num) hi,lt_trans (by norm_num) hj⟩
  have hh := active_pair hn hp hp' hij hi hj h
  refine ⟨J,h,fun hr => ?_,(Finset.card_le_card hh).trans ?_⟩
  · simpa [Ne.symm hi',Ne.symm hj'] using hh hr
  simp [Finset.card_pair hij]

#print axioms active_pair
#print axioms fock_active
end Detector.Marginal
