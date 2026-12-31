import OptimalFormula
import SharedPhase
import SharedPhaseOne
import ProgramCoherence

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

def Winner (b : HilbertBasis ι ℂ H) (V U : H ≃ₗᵢ[ℂ] H) (ψ : H) (p : ℝ)
    (σ : Joint H →L[ℂ] Joint H) :=
  ProgramState b V U p σ ∧
    singularNorm (rankOne ψ - dataMargin σ)/2 = sInf (jointCosts b V U ψ p)

theorem on_outside {J : Finset ℂ} {p : ℝ} (hz : z ∉ J) {x : H} (hx : U x = z • x) :
    onState U ψ J p x = 0 := by
  rw [onState,ContinuousLinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [ContinuousLinearMap.smul_apply]
  have he : ⟪axis U ψ i,x⟫ = 0 :=
    phase_orth (axis_spec U ψ i).1 hx (fun h => hz (h ▸ hi))
  change _ • (⟪axis U ψ i,x⟫ • axis U ψ i) = 0
  rw [he,zero_smul,smul_zero]

namespace Active
variable {J : Finset ℂ} {p : ℝ} (h : Active (atom U ψ) J p) (hp : 0 < p)
include h hp

variable (hψ : ‖ψ‖ = 1) (hV : ∀ x, V x = z • x) (hq : p ≤ 1)
include hψ hV hq

theorem least : IsLeast (jointCosts b V U ψ p) (level (atom U ψ) J p + p - 1) :=
  (h.exact_blocks hp b hψ hV hq).1

theorem value : sInf (jointCosts b V U ψ p) = level (atom U ψ) J p + p - 1 :=
  (h.least b hp hψ hV hq).csInf_eq

theorem attained : ∃ σ, Winner b V U ψ p σ := by
  obtain ⟨σ,hs,he⟩ := (h.least b hp hψ hV hq).1
  exact ⟨σ,hs,he.symm.trans (h.value b hp hψ hV hq).symm⟩

theorem blocks_iff (σ : Joint H →L[ℂ] Joint H) :
    Winner b V U ψ p σ ↔ ProgramState b V U p σ ∧
      LeftBlock σ = ((1-p:ℝ):ℂ) • rankOne (offVector U ψ J p) ∧
      RightBlock σ = (p:ℂ) • onState U ψ J p := by
  have hd := (h.exact_blocks hp b hψ hV hq).2
  have hf : ∀ τ, Winner b V U ψ p τ → LeftBlock τ = ((1-p:ℝ):ℂ) •
      rankOne (offVector U ψ J p) ∧ RightBlock τ = (p:ℂ) • onState U ψ J p :=
    fun τ ht => hd τ ht.1 (ht.2.trans (h.value b hp hψ hV hq)).le
  refine ⟨fun hs => ⟨hs.1,hf _ hs⟩,?_⟩
  rintro ⟨hs,hl,hr⟩
  obtain ⟨τ,ht⟩ := h.attained b hp hψ hV hq
  obtain ⟨ha,hb⟩ := hf _ ht
  have hm : dataMargin σ = dataMargin τ := by rw [dataMargin,dataMargin,hl,hr,ha,hb]
  exact ⟨hs,by rw [hm]; exact ht.2⟩

theorem winner_iff :
    (∃! σ, Winner b V U ψ p σ) ↔ p = 1 ∨ z ∉ J := by
  constructor
  · intro huni
    by_cases hh : p = 1
    · exact Or.inl hh
    right
    intro hz
    obtain ⟨σ,τ,hs,ht,hne,h₁,h₂,h₃,h₄⟩ := shared_phase b (h.off_unit hp hψ) hV J _ _
      (h.axis_unit hp) (fun i _ => (axis_spec U ψ i).1) h.weights h.total hz hp (hq.lt_of_ne hh)
    exact hne (huni.unique ((h.blocks_iff b hp hψ hV hq σ).mpr ⟨hs,h₁,h₃⟩)
      ((h.blocks_iff b hp hψ hV hq τ).mpr ⟨ht,h₂,h₄⟩))
  · intro hh
    obtain ⟨σ,hs⟩ := h.attained b hp hψ hV hq
    refine ⟨σ,hs,fun τ ht => ?_⟩
    obtain ⟨h₁,h₂,h₃⟩ := (h.blocks_iff b hp hψ hV hq σ).mp hs
    obtain ⟨h₄,h₅,h₆⟩ := (h.blocks_iff b hp hψ hV hq τ).mp ht
    have hr := h₆.trans h₃.symm
    rcases hh with rfl|hz
    · exact program_unique_one h₄ h₁ hr
    apply program_unique_of_phase_kernel hV h₄ h₁ (h₅.trans h₂.symm) hr
    intro x hx
    rw [h₆,ContinuousLinearMap.smul_apply,on_outside hz hx,smul_zero]

#print axioms least
#print axioms value
#print axioms attained
#print axioms blocks_iff
#print axioms winner_iff
end Active
#print axioms on_outside
end Detector.Marginal
