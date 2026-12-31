import GlobalInstability
import DisplacedMatrix
import AutonomousOrbit
import FockGenerator
import Dressing
import Autonomous42

/-! Entry points for the bounded theorem on the dressed background
and for the unbounded field on the original compact-time Fock space. -/
open Filter Topology Detector.Return
open scoped ComplexInnerProductSpace Classical
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1800000
noncomputable section
namespace Detector.Instability.FockBackground
open Boson Boson.Smear Boson.Graph FieldCuts

theorem dressed_instability (d : Profile) (q : ℕ) (ht : 0 < d.T) (hq : 0 < q)
    (D : Joint F ≃ₗᵢ[ℂ] Joint F) (hs : ∀ x, spin (D x) = D (spin x)) (e : ℝ) :
    let B := ((model d q ht hq).dress D hs).energyShift e
    B.Returns 0 ∧
    (IsOpen {V | ¬B.RayReturn V} ∧ Dense {V | ¬B.RayReturn V}) ∧
    (IsOpen {V | ¬B.Returns V} ∧ Dense {V | ¬B.Returns V}) :=
  (((model d q ht hq).dress D hs).energyShift e).global_instability

theorem uncut (d : Profile) (q : ℕ) (ht : 0 < d.T) (hq : 0 < q)
    (hamp : d.amp q ≠ 0) {κ : Type*} (basis : HilbertBasis κ ℂ (Joint F)) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ c in 𝓝[≠] (0:ℝ),
      ⟪ground q, group d q ht c d.T excited⟫ ≠ 0 ∧
      ∀ σ ∈ recurrent basis (group d q ht c d.T), k ≤ singularNorm (rankOne excited - σ) / 2 := by
  obtain ⟨E,u,v,hu,h⟩ := common_energy d q ht hq
  let A := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  let C := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have ha (p : ℝ) : hamiltonian d q p excited (E • excited + A p) := by
    simpa only [Complex.coe_smul] using (h p).1
  have hb (p : ℝ) : hamiltonian d q p (ground q) (E • ground q + C p) := by
    simpa only [Complex.coe_smul] using (h p).2
  have hw : ⟪ground q,A 1⟫ ≠ 0 := by
    change ⟪ground q,(1:ℝ) • u⟫ ≠ 0
    rw [one_smul,hu]
    exact hamp
  have hh := autonomous_family basis (group_spec d q ht) ht excited_unit
    (ground_unit q) (model d q ht hq).orth ha hb hw
  simpa only [smul_eq_mul,mul_one] using hh.2.2 1 hw

theorem original_smearing {r T : ℝ} (p : Smear r) (ht : 0 < T) {q : ℕ}
    (hq : 0 < q) (hr : 0 < r) (hrq : r < T/(4*q))
    {κ : Type*} (basis : HilbertBasis κ ℂ (Joint F)) :
    let d := p.modes ht referenceAxis_unit
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ c in 𝓝[≠] (0:ℝ),
      ⟪ground q, group d q ht c T excited⟫ ≠ 0 ∧
      ∀ σ ∈ recurrent basis (group d q ht c T), k ≤ singularNorm (rankOne excited - σ) / 2 := by
  let Y := fun x : Space => inner (𝕜 := ℝ) x referenceAxis
  let d := p.modes ht referenceAxis_unit
  have hp : 0 < d.weight q :=
    (radial_shell (b := d.weight) p.law (fun x => 2*Real.pi*q*Y x/T)
      (by fun_prop) ht hq hr hrq (phase_bound p.law Y ht (p.support _ referenceAxis_unit))
      (radial_weight p.law Y (p.regular ht _ referenceAxis_unit) q)).1
  have hn : d.amp q ≠ 0 := by
    intro hz
    simp [Profile.weight,hz] at hp
  exact uncut d q ht hq hn basis

#print axioms dressed_instability
#print axioms uncut
#print axioms original_smearing
end Detector.Instability.FockBackground
