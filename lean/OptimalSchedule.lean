import PhaseClip
import WaterLevelAtomic

open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 170000
namespace Detector.Marginal
open Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U V : H ≃ₗᵢ[ℂ] H} {ψ : H}

variable {J : Finset ℂ} {p : ℝ}

def mass (a : ℂ → ℝ) (J : Finset ℂ) := ∑ i ∈ J, a i
def residualMass (a : ℂ → ℝ) (J : Finset ℂ) := 1 - ∑ i ∈ J, a i ^ 2
def level (a : ℂ → ℝ) (J : Finset ℂ) (p : ℝ) :=
  waterRoot J.card (mass a J) (residualMass a J) p
def threshold (a : ℂ → ℝ) (J : Finset ℂ) (p : ℝ) :=
  level a J p * mass a J / (J.card * level a J p + p)
def share (a : ℂ → ℝ) (J : Finset ℂ) (p : ℝ) (i : ℂ) :=
  (a i * (J.card * level a J p + p) / mass a J - level a J p) / p

structure Active (a : ℂ → ℝ) (J : Finset ℂ) (p : ℝ) : Prop where
  ne : J.Nonempty
  pos : 0 < mass a J
  rem : 0 ≤ residualMass a J
  root : 0 < level a J p
  lower : 1 ≤ level a J p + p
  eqn : (mass a J)^2/(J.card * level a J p + p) + residualMass a J / level a J p = 1
  test : ∀ i, i ∈ J ↔ threshold a J p < a i
  weights : ∀ i ∈ J, 0 < share a J p i
  total : ∑ i ∈ J, share a J p i = 1

theorem active_exists (hψ : ‖ψ‖ = 1) (hp : 0 < p) (hq : p ≤ 1)
    (h : ∃ i j, i ≠ j ∧ 0 < atom U ψ i ∧ 0 < atom U ψ j) :
    ∃ J, Active (atom U ψ) J p := by
  obtain ⟨J,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ :=
    water_level_atomic (atom U ψ) (fun _ => norm_nonneg _) (fun I => atom_bessel U ψ I hψ) h hp hq
  exact ⟨J,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩

namespace Active
variable {a : ℂ → ℝ} (h : Active a J p) (hp : 0 < p)
include h hp
theorem strict : 0 < threshold a J p :=
  div_pos (mul_pos h.root h.pos) (add_pos_of_nonneg_of_pos (mul_nonneg
    (Nat.cast_nonneg _) h.root.le) hp)

theorem pay (i : ℂ) :
    p * (share a J p i * threshold a J p) =
      level a J p * (a i - threshold a J p) := by
  have hA := h.pos
  have hl := h.root
  have hk : 0 < (J.card:ℝ) * level a J p + p := by positivity
  unfold share threshold
  field_simp
  ring

theorem balance : 1 - ∑ i ∈ J, (a i - threshold a J p) * a i = level a J p := by
  have hl := h.root
  have hk : 0 < (J.card:ℝ) * level a J p + p := by positivity
  have he := h.eqn
  have ht : (mass a J)^2/(J.card * level a J p + p) =
      threshold a J p * mass a J / level a J p := by
    unfold threshold
    field_simp
    ring
  rw [ht,← add_div,div_eq_iff hl.ne',one_mul] at he
  simp_rw [sub_mul,← sq]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  unfold mass residualMass at he
  linarith

#print axioms strict
#print axioms pay
#print axioms balance
end Active
#print axioms active_exists
end Detector.Marginal
