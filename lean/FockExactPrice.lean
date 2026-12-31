import OptimalActive
import FockActiveFixed

/-! The exact cost and the unique optimal controller-data state of
the original resonant spin-field model at weak nonzero coupling. -/

open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 170000
namespace Detector.Marginal
open Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U V : H ≃ₗᵢ[ℂ] H} {ψ : H}

open Detector.Boson Detector.Boson.Graph Detector.Boson.Smear

def Priced {ι : Type*} (b : HilbertBasis ι ℂ H) (V U : H ≃ₗᵢ[ℂ] H)
    (ψ : H) (p : ℝ) (J : Finset ℂ) :=
  Active (atom U ψ) J p ∧
  IsLeast (jointCosts b V U ψ p) (level (atom U ψ) J p + p - 1) ∧
  ∃! σ, Winner b V U ψ p σ

theorem priced_of_exclusion {ι : Type*} (b : HilbertBasis ι ℂ H)
    (hψ : ‖ψ‖ = 1) {z : ℂ} (hV : ∀ x, V x = z • x)
    {p : ℝ} (hp : 0 < p) (hq : p ≤ 1) {J : Finset ℂ}
    (h : Active (atom U ψ) J p) (hz : z ∉ J) :
    Priced b V U ψ p J :=
  ⟨h,h.least b hp hψ hV hq,(h.winner_iff b hp hψ hV hq).mpr (.inr hz)⟩

variable {T a : ℝ} {q : ℕ} (f : Smear a)
  (hT : 0 < T) (hq : 0 < q) (ha : 0 < a) (haq : a < T/(4*q))
  {ι : Type*} (b : HilbertBasis ι ℂ (Joint F))

include hq ha haq
theorem fock_exact :
    let d := f.modes hT referenceAxis_unit
    let ψ := (d.field.probe 0 q).e
    let V := group d q hT 0 T
    let U := fun c => group d q hT c T
    ∀ᶠ c in 𝓝[≠] (0:ℝ),
      (IsLeast (jointCosts b V (U c) ψ 0) 0 ∧ ∃! σ, Winner b V (U c) ψ 0 σ) ∧
      ∀ p : ℝ, 0 < p → p ≤ 1 →
      ∃! J : Finset ℂ, J.card ≤ 2 ∧ (-1:ℂ)^q ∉ J ∧ Priced b V (U c) ψ p J := by
  intro d ψ V U
  have hn : ‖ψ‖ = 1 := (d.field.probe 0 q).en
  have hv (x : Joint F) : V x = (-1:ℂ)^q • x :=
    (free_group d q hT T x).trans (freeJoint_closes hT q x)
  filter_upwards [fock_active f hT hq ha haq] with c hc
  refine ⟨zero_price b _ hn hv,fun p hp hp' => ?_⟩
  obtain ⟨J,hJ,h₁,h₂⟩ := hc p hp hp'
  exact ⟨J,⟨h₂,h₁,priced_of_exclusion b hn hv hp hp' hJ h₁⟩,
    fun _ ht => hJ.unique_set b hp hn hv hp' ht.2.2.1⟩

theorem fock_two_price {p₀ : ℝ} (h₀ : 0 < p₀) :
    let d := f.modes hT referenceAxis_unit
    let ψ := (d.field.probe 0 q).e
    let V := group d q hT 0 T
    let U := fun c => group d q hT c T
    ∀ᶠ c in 𝓝[≠] (0:ℝ), ∀ p : ℝ, p₀ ≤ p → p ≤ 1 →
      ∃ J : Finset ℂ, J.card = 2 ∧ Priced b V (U c) ψ p J ∧
        let A := ∑ i ∈ J, atom (U c) ψ i
        let r := 1 - ∑ i ∈ J, atom (U c) ψ i ^ 2
        let B := A^2 + 2*r - p
        sInf (jointCosts b V (U c) ψ p) =
          (B + Real.sqrt (B^2 + 8*p*r))/4 + p - 1 := by
  intro d ψ V U
  have hn : ‖ψ‖ = 1 := (d.field.probe 0 q).en
  have hv (x : Joint F) : V x = (-1:ℂ)^q • x :=
    (free_group d q hT T x).trans (freeJoint_closes hT q x)
  filter_upwards [fock_active_two f hT hq ha haq h₀] with c hc
  intro p hp hp'
  obtain ⟨J,hJ,h₁,h₂⟩ := hc p hp hp'
  have hl := h₀.trans_le hp
  refine ⟨J,h₂,priced_of_exclusion b hn hv hl hp' hJ h₁,?_⟩
  rw [hJ.value b hl hn hv hp']
  norm_num [level,waterRoot,mass,residualMass,h₂]
  rfl

#print axioms priced_of_exclusion
#print axioms fock_exact
#print axioms fock_two_price
end Detector.Marginal
