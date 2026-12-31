import GraphSpectrum
import ModeContinuation
import AnalyticRay
import GraphAdjoint

/-! Spectral continuation and the two limits for the very same Dyson
propagator as Theorem 4.1, without a spectral existence assumption. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Boson.Graph
open Detector.Branch Detector.Resonant Detector.Return

theorem EigenGerm.mode {d : Profile} {q : ℕ} {x : Joint F} {s : ℝ}
    {u : ℂ → Joint F} {E : ℂ → ℂ} (h : EigenGerm d q x s u E)
    (ht : 0 < d.T) (hn : ‖x‖ = 1) {W : ℝ → Joint F ≃ₗᵢ[ℂ] Joint F}
    (hW : ∀ c, (d.field.particle c q).IsEvolution d.T (W c)) :
    Mode d.T s x W := by
  let X := fun z => graphJ q (u z)
  have hn0 : ‖X 0‖ = 1 := by dsimp only [X]; rw [h.start,hn]
  obtain ⟨v,hv⟩ := unitRay_regular h.vector hn0
  refine ⟨fun c : ℝ => (E (c:ℂ)).re,unitRay X,v,?_,energy_regular h.slope,?_,hv,?_⟩
  · simp [h.base]
  · exact (unitRay_zero hn0).trans h.start
  have he : ∀ᶠ c : ℝ in 𝓝[≠] (0:ℝ), X c ≠ 0 ∧ ((E c).re : ℂ) = E c ∧
      W c (X c) = Return.phase d.T (E c).re • X c :=
    (h.phases ht hW).filter_mono nhdsWithin_le_nhds
  filter_upwards [he] with c hc
  refine ⟨unitRay_norm hc.1,?_⟩
  rw [unitRay,map_smul,hc.2.2,smul_comm]

theorem physical_continuation (d : Profile) (q : ℕ) (ht : 0 < d.T) (hq : 0 < q)
    (hw : 0 < d.weight q) {W : ℝ → Joint F ≃ₗᵢ[ℂ] Joint F}
    (hW : ∀ c, (d.field.particle c q).IsEvolution d.T (W c)) :
    let α := (d.field.probe 0 q).e
    ∃ β : Joint F, ‖β‖ = 1 ∧ ⟪α,β⟫ = 0 ∧
      Continuation d.T ((-1:ℂ)^q) (block (Real.sqrt (d.weight q)) α β) W := by
  obtain ⟨β,nb,ho,⟨_,_,hp⟩,⟨_,_,hm⟩⟩ := analytic_pair d q ht hq hw
  have na := (d.field.probe 0 q).en
  obtain ⟨np,nm,_⟩ := orthonormal_pair na nb ho
  exact ⟨β,nb,ho,continuation_of_modes ht q (Real.sqrt_pos.mpr hw) na nb ho
    (hp.mode ht np hW) (hm.mode ht nm hW)⟩

/-- Even on the full angular space the coupled graph is self-adjoint on
the given common domain for sufficiently small real parameters. -/
theorem model_selfadjoint (d : Profile) (q : ℕ) (ht : 0 < d.T) :
    ∀ᶠ c in 𝓝 (0:ℝ), ∀ u y, coupled q (step d) c (fieldOnGraph d q) u y ↔
      ∀ v z, coupled q (step d) c (fieldOnGraph d q) v z → ⟪u,z⟫ = ⟪y,v⟫ :=
  graph_selfadjoint d q (step_pos ht) (fieldOnGraph d q) (convergence d q)

#print axioms EigenGerm.mode
#print axioms physical_continuation
#print axioms model_selfadjoint
end Detector.Boson.Graph

namespace Detector.Boson.Smear
open Detector.Return

/-- The concrete endpoint theorem. No assumptions on eigenbranches,
fixed states, cutoffs or graph operators beyond the profile and parameters. -/
theorem theorem42_concrete {T a : ℝ} {q : ℕ} (p : Smear a)
    (hT : 0 < T) (hq : 0 < q) (ha : 0 < a) (haq : a < T/(4*q)) :
    let d := p.modes hT referenceAxis_unit
    let ψ := (d.field.probe 0 q).e
    let cutoff := ParticleData.Probe.radius (2*d.G*T) (Real.sqrt (T^2*d.weight q))
    ∃ W : ℝ → (Joint F ≃ₗᵢ[ℂ] Joint F),
      (∀ c, (d.field.particle c q).IsEvolution T (W c)) ∧
      (∀ c V, (d.field.particle c q).IsEvolution T V → V = W c) ∧
      (∀ c, c ≠ 0 → |c| ≤ cutoff → Obstruction d T q c (W c)) ∧
      Tendsto (fun c => W c ψ) (𝓝 (0:ℝ)) (𝓝 ψ) ∧
      gap ψ (W 0) = 0 ∧ GapLaw ψ W ∧ ¬ContinuousAt (fun c => gap ψ (W c)) (0:ℝ) := by
  let d := p.modes hT referenceAxis_unit
  obtain ⟨W,hW,hu,hobs,hr,hz,hcond⟩ := p.theorem41_and_42 hT hq ha haq
  obtain ⟨β,hβ,ho,hc⟩ := Graph.physical_continuation d q hT hq
    (Real.sqrt_pos.mp hr) hW
  have hl := hcond β hβ ho hc
  exact ⟨W,hW,hu,hobs,(dyson_input_limit d q T W hW).2,hz,hl,discontinuity hz hl⟩

#print axioms theorem42_concrete
end Detector.Boson.Smear
