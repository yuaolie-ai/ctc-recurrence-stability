import Spectral42
import BranchError

/-! Real-analytic normalized physical eigenvectors, including the
quadratic energy remainder. All energies below are relative to Ω/2. -/
open Filter Topology Asymptotics
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Boson.Graph
open Detector.Branch Detector.Resonant Detector.Return

def PhysicalBranch (d : Profile) (q : ℕ) (W : ℝ → Joint F ≃ₗᵢ[ℂ] Joint F)
    (x : Joint F) (s : ℝ) (φ : ℝ → Joint F) (ε : ℝ → ℝ) : Prop :=
  AnalyticAt ℝ φ 0 ∧ AnalyticAt ℝ ε 0 ∧ φ 0 = x ∧ ε 0 = 0 ∧ HasDerivAt ε s 0 ∧
  ((fun c => ε c - s*c) =O[𝓝 (0:ℝ)] (fun c => c^2)) ∧
  ((fun c => φ c - x) =O[𝓝 (0:ℝ)] (fun c => c)) ∧
  ∀ᶠ c in 𝓝 (0:ℝ), ‖φ c‖ = 1 ∧
    coupled q (step d) c (fieldOnGraph d q) (φ c) ((ε c:ℂ) • φ c) ∧
    W c (φ c) = Detector.Return.phase d.T (ε c) • φ c

theorem vector_error {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {g : ℝ → H} {x v : H} (hx0 : g 0 = x) (hv : HasDerivAt g v 0) :
    (fun c => g c - x) =O[𝓝 (0:ℝ)] (fun c => c) := by
  have hlt := hv.tendsto_slope_zero.norm.eventually_lt_const
    (by linarith : ‖v‖ < ‖v‖ + 1)
  apply IsBigO.of_bound (‖v‖+1)
  have hnp : ∀ᶠ c in 𝓝[≠] (0:ℝ), ‖g c - x‖ ≤ (‖v‖+1) * ‖c‖ := by
    filter_upwards [hlt,self_mem_nhdsWithin] with c hc hne
    simp only [zero_add,hx0,norm_smul,norm_inv,Real.norm_eq_abs,← div_eq_inv_mul] at hc
    rw [Real.norm_eq_abs]
    exact ((div_lt_iff₀ (abs_pos.mpr (by exact hne : c ≠ 0))).mp hc).le
  filter_upwards [eventually_nhdsWithin_iff.mp hnp] with c hc
  by_cases hz : c = 0
  · simp [hz,hx0]
  exact hc hz

set_option maxHeartbeats 800000 in
theorem EigenGerm.physical {d : Profile} {q : ℕ} {x : Joint F} {s : ℝ}
    {u : ℂ → Joint F} {E : ℂ → ℂ} (h : EigenGerm d q x s u E)
    (ht : 0 < d.T) (hn : ‖x‖ = 1) {W : ℝ → Joint F ≃ₗᵢ[ℂ] Joint F}
    (hW : ∀ c, (d.field.particle c q).IsEvolution d.T (W c)) :
    ∃ φ ε, PhysicalBranch d q W x s φ ε := by
  let X := fun z => graphJ q (u z)
  have hn0 : ‖X 0‖ = 1 := by dsimp only [X]; rw [h.start,hn]
  have hx0 := (unitRay_zero hn0).trans h.start
  have he0 : (E ((0:ℝ):ℂ)).re = 0 := by simp [h.base]
  obtain ⟨v,hv⟩ := unitRay_regular h.vector hn0
  refine ⟨unitRay X,fun c => (E (c:ℂ)).re,unitRay_analytic h.vector hn0,
    energy_analytic h.energy,hx0,he0,energy_regular h.slope,
    energy_error (energy_analytic h.energy) he0 (energy_regular h.slope),?_,?_⟩
  · exact vector_error hx0 hv
  have htend : Tendsto (fun c : ℝ => (c:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto 0
  filter_upwards [h.phases ht hW,htend.eventually h.eigen] with c hc he
  refine ⟨unitRay_norm hc.1,⟨(‖X (c:ℂ)‖:ℂ)⁻¹ • u c,map_smul _ _ _,?_⟩,?_⟩
  · rw [map_smul,action_apply,he.2,hc.2.1,smul_comm]
    rfl
  · rw [unitRay,map_smul,hc.2.2,smul_comm]

theorem physical_pair (d : Profile) (q : ℕ) (ht : 0 < d.T) (hq : 0 < q)
    (hw : 0 < d.weight q) {W : ℝ → Joint F ≃ₗᵢ[ℂ] Joint F}
    (hW : ∀ c, (d.field.particle c q).IsEvolution d.T (W c)) :
    let α := (d.field.probe 0 q).e
    let r := Real.sqrt (d.weight q)
    ∃ β φ χ ε η, ‖β‖ = 1 ∧ ⟪α,β⟫ = 0 ∧
      PhysicalBranch d q W (plus α β) r φ ε ∧
      PhysicalBranch d q W (minus α β) (-r) χ η ∧
      ∀ᶠ c in 𝓝[≠] (0:ℝ), Detector.Return.phase d.T (ε c) ≠
        Detector.Return.phase d.T (η c) ∧ ⟪φ c,χ c⟫ = 0 := by
  obtain ⟨β,nb,ho,⟨_,_,hp⟩,⟨_,_,hm⟩⟩ := analytic_pair d q ht hq hw
  obtain ⟨np,nm,_⟩ := orthonormal_pair (d.field.probe 0 q).en nb ho
  obtain ⟨φ,ε,hφ⟩ := hp.physical ht np hW
  obtain ⟨χ,η,hχ⟩ := hm.physical ht nm hW
  refine ⟨β,φ,χ,ε,η,nb,ho,hφ,hχ,?_⟩
  obtain ⟨_,_,_,hε,h₁,_,_,f⟩ := hφ
  obtain ⟨_,_,_,hη,h₂,_,_,g⟩ := hχ
  let r := Real.sqrt (d.weight q)
  have hr : 0 < r := Real.sqrt_pos.mpr hw
  have hs : Tendsto (fun c => (ε c - η c) / c) (𝓝[≠] (0:ℝ)) (𝓝 (r - -r)) := by
    simpa only [zero_add,hε,hη,sub_zero,smul_eq_mul,div_eq_inv_mul] using
      (h₁.sub h₂).tendsto_slope_zero
  filter_upwards [eventually_phase_ne ht (by linarith : 0 < r - -r) hs,
    f.filter_mono nhdsWithin_le_nhds,g.filter_mono nhdsWithin_le_nhds] with c hne hf hg
  exact ⟨hne,PhaseWitness.cross_zero (σ := ContinuousLinearMap.id ℂ (Joint F))
    hf.1 hf.2.2 hg.2.2 hne (fun _ => rfl)⟩

#print axioms vector_error
#print axioms EigenGerm.physical
#print axioms physical_pair
end Detector.Boson.Graph
