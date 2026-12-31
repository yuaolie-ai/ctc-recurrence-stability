import PhysicalBranches
import TraceReturn

/-! Theorem 4.2 for the compact-time detector.

Trace norm is defined by trace duality against all operator contractions.
Every density is positive with unit diagonal sum in the chosen Hilbert basis.
The basis, the invariant density, and the sequence of couplings are arbitrary.
No spectral continuation, finite dimensionality, or energy bound is assumed. -/
open Filter Topology Asymptotics
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Boson.Smear
open Detector.Return

theorem theorem42_trace {T a : ℝ} {q : ℕ} (p : Smear a)
    (hT : 0 < T) (hq : 0 < q) (ha : 0 < a) (haq : a < T/(4*q)) :
    let d := p.modes hT referenceAxis_unit
    let α := (d.field.probe 0 q).e
    ∃ W : ℝ → Joint F ≃ₗᵢ[ℂ] Joint F,
      (∀ c, (d.field.particle c q).IsEvolution T (W c)) ∧
      (∀ c V, (d.field.particle c q).IsEvolution T V → V = W c) ∧
      ((fun c => W c α - α) =O[𝓝 (0:ℝ)] (fun c => c)) ∧
      Tendsto (fun c => W c α) (𝓝 (0:ℝ)) (𝓝 α) ∧
      ∀ {κ : Type*} (b : HilbertBasis κ ℂ (Joint F)),
        traceGap b α (W 0) = 0 ∧
        (∀ᶠ c in 𝓝[≠] (0:ℝ), (recurrent b (W c)).Nonempty) ∧
        ((fun c => traceGap b α (W c) - 1/2) =O[𝓝[≠] (0:ℝ)] (fun c => c^2)) ∧
        Tendsto (fun c => traceGap b α (W c)) (𝓝[≠] (0:ℝ)) (𝓝 (1/2:ℝ)) ∧
        ¬ContinuousAt (fun c => traceGap b α (W c)) (0:ℝ) ∧
        ∀ {ι : Type*} {l : Filter ι} [l.NeBot] {c : ι → ℝ}, Tendsto c l (𝓝[≠] (0:ℝ)) →
          ∀ ρ : ι → Joint F →L[ℂ] Joint F, (∀ᶠ i in l, ρ i ∈ recurrent b (W (c i))) →
            ¬Tendsto (fun i => traceNorm b (rankOne α - ρ i)) l (𝓝 0) := by
  let d := p.modes hT referenceAxis_unit
  obtain ⟨W,hW,hu,_,ht,hz,hl,_⟩ := p.theorem42_concrete hT hq ha haq
  have hn := (d.field.probe 0 q).en
  refine ⟨W,hW,hu,(dyson_input_limit d q T W hW).1,ht,?_⟩
  intro κ b
  obtain ⟨h0,hne,ho,hlim,hdisc⟩ := trace_law b hn hz hl
  exact ⟨h0,hne,ho,hlim,hdisc,fun hc ρ hρ => no_return_family b hn hl hc ρ hρ⟩

/-- The profile and a Hilbert basis can both be constructed from the
physical parameters. The displayed limit therefore has a concrete instance. -/
theorem theorem42_witness {T : ℝ} {q : ℕ} (hT : 0 < T) (hq : 0 < q) :
    ∃ (a : ℝ) (p : Smear a) (s : Set (Joint F)) (b : HilbertBasis s ℂ (Joint F))
      (W : ℝ → Joint F ≃ₗᵢ[ℂ] Joint F),
      let d := p.modes hT referenceAxis_unit
      let α := (d.field.probe 0 q).e
      0 < a ∧ a < T/(4*q) ∧ (∀ c, (d.field.particle c q).IsEvolution T (W c)) ∧
      traceGap b α (W 0) = 0 ∧ (∀ᶠ c in 𝓝[≠] (0:ℝ), (recurrent b (W c)).Nonempty) ∧
      ((fun c => traceGap b α (W c) - 1/2) =O[𝓝[≠] (0:ℝ)] (fun c => c^2)) ∧
      Tendsto (fun c => traceGap b α (W c)) (𝓝[≠] (0:ℝ)) (𝓝 (1/2:ℝ)) := by
  have hr : 0 < T/(4*(q:ℝ)) := by positivity
  obtain ⟨a,ha,haq⟩ := exists_between hr
  obtain ⟨p⟩ := smear_exists ha
  have he : Orthonormal ℂ ((↑) : (∅ : Set (Joint F)) → Joint F) :=
    ⟨fun i => False.elim i.property,fun i _ _ => False.elim i.property⟩
  obtain ⟨s,b,_,_⟩ := he.exists_hilbertBasis_extension
  obtain ⟨W,hW,_,_,_,hw⟩ := theorem42_trace.{0,0} p hT hq ha haq
  obtain ⟨h0,hne,ho,ht,_⟩ := hw b
  exact ⟨a,p,s,b,W,ha,haq,hW,h0,hne,ho,ht⟩

#print axioms theorem42_trace
#print axioms theorem42_witness
end Detector.Boson.Smear
