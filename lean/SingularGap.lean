import TraceEquivalence

/-! Physical fixed states are unchanged by an overall phase. Their
singular-value costs are exactly the former operational costs. -/
open Filter Topology Asymptotics
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {κ : Type*} (b : HilbertBasis κ ℂ H) {ψ : H}
    {U V : H ≃ₗᵢ[ℂ] H} {z : ℂ}

def singularCosts (ψ : H) (U : H ≃ₗᵢ[ℂ] H) : Set ℝ :=
  {r | ∃ σ ∈ recurrent b U, r = singularNorm (rankOne ψ - σ) / 2}

def singularGap (ψ : H) (U : H ≃ₗᵢ[ℂ] H) := sInf (singularCosts b ψ U)

variable [CompleteSpace H]

theorem phase_fixed (hz : z ≠ 0) (he : ∀ x, U x = z • V x) :
    recurrent b U = recurrent b V := by
  ext σ
  rw [recurrent_iff,recurrent_iff]
  simp only [he,map_smul,smul_right_inj hz]

theorem singular_costs_eq (hψ : ‖ψ‖ = 1) (U : H ≃ₗᵢ[ℂ] H) :
    singularCosts b ψ U = costs ψ U := by
  ext r
  constructor
  · rintro ⟨σ,hs,rfl⟩
    obtain ⟨hn,hu⟩ := (recurrent_iff b).mp hs
    exact ⟨σ,hn,hu,by rw [singular_distance hψ hn]; ring⟩
  · rintro ⟨σ,hn,hu,rfl⟩
    exact ⟨σ,(recurrent_iff b).mpr ⟨hn,hu⟩,by rw [singular_distance hψ hn]; ring⟩

theorem singular_gap_eq (hψ : ‖ψ‖ = 1) (hz : z ≠ 0) (he : ∀ x, U x = z • V x) :
    singularGap b ψ U = gap ψ V := by
  have hc : singularCosts b ψ U = singularCosts b ψ V := by
    simp only [singularCosts,phase_fixed b hz he]
  exact congrArg sInf (hc.trans (singular_costs_eq b hψ V))

theorem singular_no_family (hψ : ‖ψ‖ = 1) {W : ℝ → H ≃ₗᵢ[ℂ] H}
    (hl : Tendsto (fun c => singularGap b ψ (W c)) (𝓝[≠] (0:ℝ)) (𝓝 (1/2:ℝ)))
    {ι : Type*} {l : Filter ι} [l.NeBot] {c : ι → ℝ} (hc : Tendsto c l (𝓝[≠] (0:ℝ)))
    (ρ : ι → H →L[ℂ] H) (hρ : ∀ᶠ i in l, ρ i ∈ recurrent b (W (c i))) :
    ¬ Tendsto (fun i => singularNorm (rankOne ψ - ρ i)) l (𝓝 0) := by
  intro hm
  have hh : (2:ℝ) * (1/2) ≤ 0 := by
    refine le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := (2:ℝ))).mul (hl.comp hc)) hm ?_
    filter_upwards [hρ] with i hi
    have hn := ((recurrent_iff b).mp hi).1
    change 2 * singularGap b ψ (W (c i)) ≤ singularNorm (rankOne ψ - ρ i)
    rw [singularGap,singular_costs_eq b hψ,
      ← (trace_duality b (density_difference hψ hn)).2.2.1]
    exact trace_bound b hψ hi
  norm_num at hh

#print axioms phase_fixed
#print axioms singular_costs_eq
#print axioms singular_gap_eq
#print axioms singular_no_family
end Detector.Return
