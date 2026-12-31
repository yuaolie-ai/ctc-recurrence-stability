import IntervalIdentity
import DensityTrace

/-! Theorem 4.2 with the autonomous Schrödinger group and the sum of
singular values. The same Hamiltonian also generates every two-time
Dyson propagator. -/
open Filter Topology Asymptotics
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Boson.Smear
open Detector.Return Detector.Generator Detector.Boson.Graph

theorem theorem42_full {T a : ℝ} {q : ℕ} (p : Smear a)
    (hT : 0 < T) (hq : 0 < q) (ha : 0 < a) (haq : a < T/(4*q)) :
    let d := p.modes hT referenceAxis_unit
    let α := (d.field.probe 0 q).e
    let G := group d q hT
    let U := fun c => G c T
    (∀ c, Autonomous (hamiltonian d q c) (G c) ∧
      (∀ V, Autonomous (hamiltonian d q c) V → V = G c)) ∧
    (∀ c s t, ∃! V : Joint F ≃ₗᵢ[ℂ] Joint F,
      (d.field.particle c q).IsInterval s t V ∧
      ∀ x, V x = G 0 (-t) (G c (t-s) (G 0 s x))) ∧
    (∀ c V, (d.field.particle c q).IsEvolution T V → ∀ x, U c x = (-1:ℂ)^q • V x) ∧
    Tendsto (fun c => U c α) (𝓝 (0:ℝ)) (𝓝 ((-1:ℂ)^q • α)) ∧
    ∀ {κ : Type*} (b : HilbertBasis κ ℂ (Joint F)),
      (∀ σ, IsDensity b σ → HasSingularSum σ 1 ∧
        HasSingularSum (rankOne α - σ) (traceNorm b (rankOne α - σ)) ∧
        ∃! R, IsModulus (rankOne α - σ) R ∧
          HasSum (fun i => ⟪b i,R (b i)⟫) (singularNorm (rankOne α - σ) : ℂ)) ∧
      singularGap b α (U 0) = 0 ∧
      (∀ᶠ c in 𝓝[≠] (0:ℝ), (recurrent b (U c)).Nonempty) ∧
      ((fun c => singularGap b α (U c) - 1/2) =O[𝓝[≠] (0:ℝ)] (fun c => c^2)) ∧
      Tendsto (fun c => singularGap b α (U c)) (𝓝[≠] (0:ℝ)) (𝓝 (1/2:ℝ)) ∧
      ¬ContinuousAt (fun c => singularGap b α (U c)) (0:ℝ) ∧
      ∀ {ι : Type*} {l : Filter ι} [l.NeBot] {c : ι → ℝ}, Tendsto c l (𝓝[≠] (0:ℝ)) →
        ∀ ρ : ι → Joint F →L[ℂ] Joint F, (∀ᶠ i in l, ρ i ∈ recurrent b (U (c i))) →
          ¬Tendsto (fun i => singularNorm (rankOne α - ρ i)) l (𝓝 0) := by
  let d := p.modes hT referenceAxis_unit
  let α := (d.field.probe 0 q).e
  let U := fun c => group d q hT c T
  have hn : ‖α‖ = 1 := (d.field.probe 0 q).en
  obtain ⟨W,hW,_,_,ht,hz,hl,hd⟩ := p.theorem42_concrete hT hq ha haq
  have hu (c : ℝ) (x : Joint F) : U c x = (-1:ℂ)^q • W c x :=
    period_all d q hT c (hW c) x
  refine ⟨?_,?_,fun c _ h => period_all d q hT c h,?_,?_⟩
  · intro c
    exact ⟨group_spec d q hT c,fun _ h =>
      h.unique (hamiltonian_adjoint d q hT c) (hamiltonian_dense d q c) (group_spec d q hT c)⟩
  · intro c s t
    obtain ⟨V,hv,he⟩ := propagator_unique d q hT c s t
    exact ⟨V,⟨hv,(interval_iff d q hT c s t V).mp hv⟩,fun _ h => he _ h.1⟩
  · exact (ht.const_smul ((-1:ℂ)^q)).congr fun c => (hu c α).symm
  intro κ b
  have hnz : (-1:ℂ)^q ≠ 0 := pow_ne_zero _ (by norm_num)
  have he (c : ℝ) : singularGap b α (U c) = gap α (W c) :=
    singular_gap_eq b hn hnz (hu c)
  have hlim : Tendsto (fun c => singularGap b α (U c)) (𝓝[≠] (0:ℝ)) (𝓝 (1/2:ℝ)) :=
    hl.2.2.congr fun c => (he c).symm
  refine ⟨?_,(he 0).trans hz,?_,?_,hlim,?_,fun hc ρ hρ => singular_no_family b hn hlim hc ρ hρ⟩
  · intro σ hs
    obtain ⟨_,h₁,h₂,h₃⟩ := trace_duality b (density_difference hn ((density_iff b).mp hs))
    refine ⟨((density_singular_iff b).mp hs).2.2,h₁,?_⟩
    exact (h₂ ▸ h₃)
  · filter_upwards [hl.1] with c hc
    change (recurrent b (U c)).Nonempty
    rw [phase_fixed b hnz (hu c)]
    obtain ⟨_,σ,hs,hf,_⟩ := hc
    exact ⟨σ,(recurrent_iff b).mpr ⟨hs,hf⟩⟩
  · change (fun c => singularGap b α (U c) - 1/2) =O[𝓝[≠] (0:ℝ)] (fun c => c^2)
    simp only [he]
    exact hl.2.1
  · change ¬ContinuousAt (fun c => singularGap b α (U c)) (0:ℝ)
    simp only [he]
    exact hd

#print axioms theorem42_full
end Detector.Boson.Smear
