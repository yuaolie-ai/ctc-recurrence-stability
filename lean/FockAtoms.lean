import FockAtomsBranch

/-! The two resonant atoms of the full Fock endpoint lie away from the
free scalar phase on both sides of zero coupling. -/
open Filter Topology
noncomputable section
namespace Detector.Marginal
open Detector.Return Detector.Boson Detector.Boson.Graph Detector.Boson.Smear
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 170000

theorem fock_atoms {T a : ℝ} {q : ℕ} (f : Smear a)
    (hT : 0 < T) (hq : 0 < q) (ha : 0 < a) (haq : a < T/(4*q)) :
    let d := f.modes hT referenceAxis_unit
    let ψ := (d.field.probe 0 q).e
    let U := fun c => group d q hT c T
    ∀ᶠ c in 𝓝[≠] (0:ℝ), ∃ i j, i ≠ j ∧
      0.707 < atom (U c) ψ i ∧ 0.707 < atom (U c) ψ j ∧
      i ≠ (-1:ℂ)^q ∧ j ≠ (-1:ℂ)^q := by
  intro d ψ U
  have hn := (d.field.probe 0 q).en
  obtain ⟨W,hW,_,_,hr,_,_⟩ := f.theorem41_and_42 hT hq ha haq
  obtain ⟨β,hβ,ho,hc⟩ := physical_continuation d q hT hq (Real.sqrt_pos.mp hr) hW
  have hp : (-1:ℂ)^q ≠ 0 := by simp
  have hu (c : ℝ) (x : Joint F) : U c x = (-1:ℂ)^q • W c x :=
    period_all d q hT c (hW c) x
  apply branch_atoms hT hr hp hp hn hβ ho hc hu
  rw [← one_div,lt_div_iff₀ (by positivity : 0 < Real.sqrt 2)]
  have hs : Real.sqrt 2 < (1000:ℝ)/707 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith only [hs]

#print axioms fock_atoms
end Detector.Marginal
