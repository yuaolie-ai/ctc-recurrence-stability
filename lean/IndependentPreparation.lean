import MarginalCost
import BlockPreparation

/-! Independence for a classical controller readout within the set of
invariant joint states, and the uniform Fock-space cost on that same set. -/
open Filter Topology
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
namespace Detector.Marginal
open Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι : Type*} (b : HilbertBasis ι ℂ H) {V U : H ≃ₗᵢ[ℂ] H}

def choices (V U : H ≃ₗᵢ[ℂ] H) (p : ℝ) : Set (H →L[ℂ] H) :=
  {D | ∃ σ, ProgramState b V U p σ ∧ dataMargin σ = D}

def Independent (V U : H ≃ₗᵢ[ℂ] H) : Prop :=
  ∀ p ∈ Set.Icc (0:ℝ) 1, choices b V U p = choices b V U 0

def jointCosts (V U : H ≃ₗᵢ[ℂ] H) (ψ : H) (p : ℝ) : Set ℝ :=
  {d | ∃ σ, ProgramState b V U p σ ∧
    d = singularNorm (rankOne ψ - dataMargin σ)/2}

variable [CompleteSpace H]
theorem independent_iff (hv : ∃ ρ, BranchState V ρ) (hu : ∃ τ, BranchState U τ) :
    Independent b V U ↔ ∀ D, BranchState V D ↔ BranchState U D := by
  have h₀ (D) : D ∈ choices b V U 0 ↔ BranchState V D := by
    rw [choices,Set.mem_setOf_eq,program_iff b hv hu (by norm_num) (by norm_num)]
    constructor
    · rintro ⟨ρ,τ,hr,_,rfl⟩
      simpa [mix] using hr
    · intro hd
      obtain ⟨τ,ht⟩ := hu
      exact ⟨D,τ,hd,ht,by simp [mix]⟩
  have h₁ (D) : D ∈ choices b V U 1 ↔ BranchState U D := by
    rw [choices,Set.mem_setOf_eq,program_iff b hv hu (by norm_num) (by norm_num)]
    constructor
    · rintro ⟨ρ,τ,_,ht,rfl⟩
      simpa [mix] using ht
    · intro hd
      obtain ⟨ρ,hr⟩ := hv
      exact ⟨ρ,D,hr,hd,by simp [mix]⟩
  constructor
  · intro h D
    rw [← h₀,← h₁,h 1 (by simp)]
  intro h p hp
  ext D
  rw [h₀,choices,Set.mem_setOf_eq,program_iff b hv hu hp.1 hp.2]
  constructor
  · rintro ⟨ρ,τ,hr,ht,rfl⟩
    refine ⟨normal_mix hp.1 hp.2 hr.1 ht.1,?_⟩
    intro v
    simp only [mix,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      map_add,map_smul,hr.2,((h τ).mpr ht).2]
  · intro hd
    refine ⟨D,D,hd,(h D).mp hd,?_⟩
    rw [mix,← add_smul,← Complex.ofReal_add,sub_add_cancel,Complex.ofReal_one,one_smul]

open Detector.Boson Detector.Boson.Graph Detector.Boson.Smear
theorem joint_fock {T a : ℝ} {q : ℕ} (f : Smear a)
    (hT : 0 < T) (hq : 0 < q) (ha : 0 < a) (haq : a < T/(4*q))
    {κ : Type*} (e : HilbertBasis κ ℂ (Joint F)) :
    let d := f.modes hT referenceAxis_unit
    let ψ := (d.field.probe 0 q).e
    let V := group d q hT 0 T
    let U := fun c => group d q hT c T
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ c in 𝓝[≠] (0:ℝ), ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      (jointCosts e V (U c) ψ p).Nonempty ∧
      |sInf (jointCosts e V (U c) ψ p) - p/2| ≤ C*c^2 := by
  let d := f.modes hT referenceAxis_unit
  let ψ := (d.field.probe 0 q).e
  let V := group d q hT 0 T
  let U := fun c => group d q hT c T
  have hv (x : Joint F) : V x = (-1:ℂ)^q • x :=
    (free_group d q hT T x).trans (freeJoint_closes hT q x)
  obtain ⟨C,hC,h⟩ := fock_cost f hT hq ha haq
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with c hc
  intro p hp hp'
  obtain ⟨hs,hd⟩ := hc p hp hp'
  obtain ⟨_,_,τ,_,ht,he,_⟩ := hs
  have hu : ∃ τ, BranchState (U c) τ := ⟨τ,ht,he⟩
  have eq : jointCosts e V (U c) ψ p = attainable ψ (U c) p :=
    joint_costs_eq e hv hu hp hp' ψ
  change (jointCosts e V (U c) ψ p).Nonempty ∧
    |sInf (jointCosts e V (U c) ψ p) - p/2| ≤ C*c^2
  rw [eq]
  exact ⟨(hc p hp hp').1,hd⟩

#print axioms independent_iff
#print axioms joint_fock
end Detector.Marginal
