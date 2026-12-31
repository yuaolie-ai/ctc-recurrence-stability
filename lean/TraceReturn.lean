import BasisTrace
import BasisState
import OperatorRoot
import TraceBasisDual

/-! The infimum over all positive unit-trace invariant operators. -/
open Filter Topology Asymptotics
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {κ : Type*} (b : HilbertBasis κ ℂ H) {σ : H →L[ℂ] H} {ψ : H}
    {U : H ≃ₗᵢ[ℂ] H} {W : ℝ → H ≃ₗᵢ[ℂ] H}

def IsDensity (σ : H →L[ℂ] H) : Prop :=
  (∀ v u, ⟪σ v,u⟫ = ⟪v,σ u⟫) ∧ (∀ v, 0 ≤ (⟪v,σ v⟫).re) ∧
  HasSum (fun i => (⟪b i,σ (b i)⟫).re) 1

def recurrent (U : H ≃ₗᵢ[ℂ] H) : Set (H →L[ℂ] H) :=
  {σ | IsDensity b σ ∧ ∀ v, U (σ (U.symm v)) = σ v}

def traceCosts (ψ : H) (U : H ≃ₗᵢ[ℂ] H) : Set ℝ :=
  {r | ∃ σ ∈ recurrent b U, r = traceNorm b (rankOne ψ - σ) / 2}

def traceGap (ψ : H) (U : H ≃ₗᵢ[ℂ] H) := sInf (traceCosts b ψ U)

variable [CompleteSpace H]

theorem density_iff : IsDensity b σ ↔ NormalState σ := by
  constructor
  · rintro ⟨hs,hp,ht⟩
    exact normalState_of_basis b ht (operator_root σ hs hp)
  · intro h
    exact basis_of_normalState h b

theorem recurrent_iff : σ ∈ recurrent b U ↔ NormalState σ ∧ ∀ v, U (σ v) = σ (U v) := by
  constructor
  · rintro ⟨hs,hu⟩
    exact ⟨(density_iff b).mp hs,fun v => by simpa using hu (U v)⟩
  · rintro ⟨hs,hu⟩
    exact ⟨(density_iff b).mpr hs,fun v => by rw [hu,U.apply_symm_apply]⟩

theorem trace_costs_eq (hψ : ‖ψ‖ = 1) (U : H ≃ₗᵢ[ℂ] H) :
    traceCosts b ψ U = costs ψ U := by
  ext r
  constructor
  · rintro ⟨σ,hs,rfl⟩
    obtain ⟨hn,hu⟩ := (recurrent_iff b).mp hs
    exact ⟨σ,hn,hu,by rw [trace_norm_eq b hψ hn]; ring⟩
  · rintro ⟨σ,hn,hu,rfl⟩
    exact ⟨σ,(recurrent_iff b).mpr ⟨hn,hu⟩,by rw [trace_norm_eq b hψ hn]; ring⟩

theorem trace_gap_eq (hψ : ‖ψ‖ = 1) : traceGap b ψ U = gap ψ U :=
  congrArg sInf (trace_costs_eq b hψ U)

theorem trace_bound (hψ : ‖ψ‖ = 1) (hσ : σ ∈ recurrent b U) :
    2 * gap ψ U ≤ traceNorm b (rankOne ψ - σ) := by
  obtain ⟨hn,hu⟩ := (recurrent_iff b).mp hσ
  rw [trace_norm_eq b hψ hn]
  have ht : distance ψ σ ∈ costs ψ U := ⟨σ,hn,hu,rfl⟩
  exact mul_le_mul_of_nonneg_left (csInf_le ⟨_,costs_lower ψ U⟩ ht) (by norm_num)

/-- This covers arbitrary sequences of nonzero couplings tending to zero
and nets, with no continuity of the chosen invariant states. -/
theorem no_return_family (hψ : ‖ψ‖ = 1) (h : GapLaw ψ W)
    {ι : Type*} {l : Filter ι} [l.NeBot] {c : ι → ℝ} (hc : Tendsto c l (𝓝[≠] (0:ℝ)))
    (ρ : ι → H →L[ℂ] H) (hρ : ∀ᶠ i in l, ρ i ∈ recurrent b (W (c i))) :
    ¬ Tendsto (fun i => traceNorm b (rankOne ψ - ρ i)) l (𝓝 0) := by
  intro hz
  have he : (2:ℝ) * (1/2) ≤ 0 := le_of_tendsto_of_tendsto
    ((tendsto_const_nhds (x := (2:ℝ))).mul (h.2.2.comp hc)) hz
    (hρ.mono fun _ hi => trace_bound b hψ hi)
  norm_num at he

theorem trace_law (hψ : ‖ψ‖ = 1) (hz : gap ψ (W 0) = 0) (h : GapLaw ψ W) :
    traceGap b ψ (W 0) = 0 ∧
    (∀ᶠ c in 𝓝[≠] (0:ℝ), (recurrent b (W c)).Nonempty) ∧
    ((fun c => traceGap b ψ (W c) - 1/2) =O[𝓝[≠] (0:ℝ)] (fun c => c^2)) ∧
    Tendsto (fun c => traceGap b ψ (W c)) (𝓝[≠] (0:ℝ)) (𝓝 (1/2:ℝ)) ∧
    ¬ContinuousAt (fun c => traceGap b ψ (W c)) (0:ℝ) := by
  simp only [trace_gap_eq b hψ]
  refine ⟨hz,?_,h.2.1,h.2.2,discontinuity hz h⟩
  filter_upwards [h.1] with c hc
  obtain ⟨_,σ,hn,hu,_⟩ := hc
  exact ⟨σ,(recurrent_iff b).mpr ⟨hn,hu⟩⟩

#print axioms density_iff
#print axioms recurrent_iff
#print axioms trace_costs_eq
#print axioms trace_gap_eq
#print axioms trace_bound
#print axioms no_return_family
#print axioms trace_law
end Detector.Return
