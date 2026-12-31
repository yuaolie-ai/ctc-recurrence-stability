import OptimalUniqueness
import OneAtom
import SharedPhaseZero

open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 170000
namespace Detector.Marginal
open Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U V : H ≃ₗᵢ[ℂ] H} {ψ : H}

variable {ι : Type*} (b : HilbertBasis ι ℂ H) {z : ℂ}

namespace Active
variable {J : Finset ℂ} {p : ℝ} (h : Active (atom U ψ) J p) (hp : 0 < p)
include h hp

theorem on_support {i : ℂ} (hi : i ∈ J) :
    onState U ψ J p (axis U ψ i) ≠ 0 := by
  rw [onState,ContinuousLinearMap.sum_apply,Finset.sum_eq_single_of_mem i hi]
  · rw [ContinuousLinearMap.smul_apply]
    apply smul_ne_zero (Complex.ofReal_ne_zero.mpr (h.weights i hi).ne')
    have hn := h.axis_unit hp i hi
    change ⟪axis U ψ i,axis U ψ i⟫ • axis U ψ i ≠ 0
    rw [inner_self_eq_norm_sq_to_K,hn]
    have hh : axis U ψ i ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
    simpa using hh
  · intro j _ hne
    rw [ContinuousLinearMap.smul_apply]
    have ho := phase_orth (axis_spec U ψ j).1 (axis_spec U ψ i).1 hne
    change _ • (⟪axis U ψ j,axis U ψ i⟫ • axis U ψ j) = 0
    rw [ho,zero_smul,smul_zero]

include b in
theorem unique_set (hψ : ‖ψ‖ = 1) (hV : ∀ x, V x = z • x) (hq : p ≤ 1)
    {J' : Finset ℂ} (h' : Active (atom U ψ) J' p) : J' = J := by
  obtain ⟨σ,hs⟩ := h.attained b hp hψ hV hq
  have he := (((h.blocks_iff b hp hψ hV hq σ).mp hs).2.2.symm.trans
    ((h'.blocks_iff b hp hψ hV hq σ).mp hs).2.2)
  have hc := smul_right_injective (H →L[ℂ] H) (Complex.ofReal_ne_zero.mpr hp.ne') he
  ext i
  constructor
  · intro hi
    by_contra hn
    apply h'.on_support hp hi
    rw [← hc,on_outside hn (axis_spec U ψ i).1]
  intro hi
  by_contra hn
  apply h.on_support hp hi
  rw [hc,on_outside hn (axis_spec U ψ i).1]

#print axioms on_support
#print axioms unique_set
end Active

/-- The answer in terms of spectral data. Includes arbitrary degeneracy
and does not require the on-gate to have a complete eigenbasis. -/
theorem spectral_price (hψ : ‖ψ‖ = 1) (hV : ∀ x, V x = z • x)
    {p : ℝ} (hp : 0 < p) (hq : p ≤ 1)
    (h : ∃ i j, i ≠ j ∧ 0 < atom U ψ i ∧ 0 < atom U ψ j) :
    ∃! J, Active (atom U ψ) J p ∧
      IsLeast (jointCosts b V U ψ p) (level (atom U ψ) J p + p - 1) ∧
      ((∃! σ, Winner b V U ψ p σ) ↔ p = 1 ∨ z ∉ J) := by
  obtain ⟨J,hJ⟩ := active_exists hψ hp hq h
  exact ⟨J,⟨hJ,hJ.least b hp hψ hV hq,hJ.winner_iff b hp hψ hV hq⟩,
    fun _ hh => hJ.unique_set b hp hψ hV hq hh.1⟩

theorem zero_price (U : H ≃ₗᵢ[ℂ] H) (hψ : ‖ψ‖ = 1) (hV : ∀ x, V x = z • x) :
    IsLeast (jointCosts b V U ψ 0) 0 ∧ ∃! σ, Winner b V U ψ 0 σ := by
  obtain ⟨hleast,hf⟩ := program_unique_zero b U hψ hV
  refine ⟨hleast,?_⟩
  simp only [Winner,hleast.csInf_eq,hf]
  exact ⟨_,rfl,fun _ h => h⟩

#print axioms spectral_price
#print axioms zero_price
end Detector.Marginal
