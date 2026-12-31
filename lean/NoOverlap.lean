import OptimalUniqueness
import OneAtomZero

/-! A positive activation probability allows normalization of the right
compression even before feasibility of the on branch is known. When the
target has no phase overlap, uniqueness of the full optimum requires both
uniqueness of the on state and exclusion of a shared phase unless p = 1. -/
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
namespace Detector.Marginal
open Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type*} (b : HilbertBasis ι ℂ H)
  {U V : H ≃ₗᵢ[ℂ] H} {ψ : H} {p : ℝ} {z i : ℂ}

open Detector.FieldCuts Detector.Autonomy

theorem right_normal {σ : Joint H →L[ℂ] Joint H} (hp : 0 < p)
    (hσ : ProgramState b V U p σ) :
    ∃ τ, BranchState U τ ∧ RightBlock σ = (p:ℂ) • τ := by
  obtain ⟨hs,hn,_,ht,hc⟩ := hσ
  let A := RightBlock σ
  have sym (x y : H) : ⟪A x,y⟫ = ⟪x,A y⟫ := by
    have h := hs (pair 0 x) (pair 0 y)
    simp only [inner_split,fst,snd,inner_zero_left,inner_zero_right,zero_add] at h
    exact h
  have pos (x : H) : 0 ≤ (⟪x,A x⟫).re := by
    have h := hn (pair 0 x)
    simp only [inner_split,fst,snd,inner_zero_left,zero_add] at h
    exact h
  have commute (x : H) : U (A x) = A (U x) := by
    have hw : controlled V U (pair 0 x) = pair 0 (U x) := by
      change pair (V 0) (U x) = _
      rw [map_zero]
    have h := hc (pair 0 x)
    rw [hw] at h
    exact congrArg (fun y : Joint H => y true) h
  refine ⟨((p⁻¹:ℝ):ℂ) • A,⟨(density_iff b).mp ⟨?_,?_,?_⟩,?_⟩,?_⟩
  · intro x y
    simp only [ContinuousLinearMap.smul_apply,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,sym]
  · intro x
    rw [ContinuousLinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul]
    exact mul_nonneg (inv_nonneg.mpr hp.le) (pos x)
  · simp only [ContinuousLinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul]
    simpa only [inv_mul_cancel₀ hp.ne'] using ht.mul_left p⁻¹
  · intro x
    rw [ContinuousLinearMap.smul_apply,map_smul,commute,ContinuousLinearMap.smul_apply]
  · rw [Complex.ofReal_inv,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hp.ne')]

theorem program_iff_on (hV : ∀ x, V x = z • x) (hp : 0 < p) (hq : p ≤ 1) :
    (∃ σ, ProgramState b V U p σ) ↔ ∃ τ, BranchState U τ := by
  constructor
  · rintro ⟨σ,hσ⟩
    obtain ⟨τ,hτ,_⟩ := right_normal b hp hσ
    exact ⟨τ,hτ⟩
  · rintro ⟨τ,hτ⟩
    have ht : BranchState V τ := ⟨hτ.1,fun x => by rw [hV,hV,map_smul]⟩
    obtain ⟨σ,hσ,_⟩ := realize_program b hp.le hq ht hτ
    exact ⟨σ,hσ⟩

theorem no_overlap_winner (hψ : ‖ψ‖ = 1) (hV : ∀ x, V x = z • x)
    (hp : 0 < p) (hq : p ≤ 1) (ha : ∀ i, atom U ψ i = 0)
    (σ : Joint H →L[ℂ] Joint H) :
    Winner b V U ψ p σ ↔ ProgramState b V U p σ ∧
      LeftBlock σ = ((1-p:ℝ):ℂ) • rankOne ψ := by
  unfold Winner
  apply and_congr_right
  intro hs
  have hu := (program_iff_on b hV hp hq).mp (show ∃ σ, ProgramState b V U p σ from ⟨σ,hs⟩)
  obtain ⟨hl,he,_⟩ := no_atom b hψ hV hu hp hq ha
  rw [hl.csInf_eq,← he σ hs]
  exact ⟨fun h => h.le,fun h => le_antisymm h (hl.2
    (show singularNorm (rankOne ψ - dataMargin σ)/2 ∈ jointCosts b V U ψ p from ⟨σ,hs,rfl⟩))⟩

theorem no_overlap_unique (hψ : ‖ψ‖ = 1) (hV : ∀ x, V x = z • x)
    (hp : 0 < p) (hq : p ≤ 1) (ha : ∀ i, atom U ψ i = 0) :
    (∃! σ, Winner b V U ψ p σ) ↔
      (∃! τ, BranchState U τ) ∧ (p = 1 ∨ ∀ x, U x = z • x → x = 0) := by
  have win := no_overlap_winner b hψ hV hp hq ha
  have realize (τ : H →L[ℂ] H) (ht : BranchState U τ) :
      ∃ σ, Winner b V U ψ p σ ∧ RightBlock σ = (p:ℂ) • τ := by
    have hoff : BranchState V (rankOne ψ) :=
      ⟨normal_pure hψ,fun x => by rw [hV,hV,map_smul]⟩
    obtain ⟨σ,hσ,hl,hr⟩ := realize_blocks b hp.le hq hoff ht
    exact ⟨σ,(win σ).mpr ⟨hσ,hl⟩,hr⟩
  constructor
  · intro h
    obtain ⟨σ,hσ⟩ := h.exists
    obtain ⟨τ,hτ,hr⟩ := right_normal b hp hσ.1
    constructor
    · refine ⟨τ,hτ,fun T ht => ?_⟩
      obtain ⟨γ,hγ,hg⟩ := realize T ht
      rw [h.unique hγ hσ,hr] at hg
      exact smul_right_injective (H →L[ℂ] H) (Complex.ofReal_ne_zero.mpr hp.ne') hg.symm
    by_cases he : p = 1
    · exact Or.inl he
    right
    intro x hx
    by_contra hx0
    let y := (‖x‖:ℂ)⁻¹ • x
    have hy : ‖y‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hx0
    have hye : U y = z • y := by unfold y; rw [map_smul,hx,smul_comm]
    have hh : ∀ i ∈ ({z} : Finset ℂ), U y = i • y := by
      intro i hi
      rw [Finset.mem_singleton.mp hi,hye]
    obtain ⟨A,B,hA,hB,hne,hL,hL',_⟩ := shared_phase b hψ hV {z} (fun _ => y)
      (fun _ => 1) (fun _ _ => hy) hh (fun _ _ => zero_lt_one) (by simp)
      (Finset.mem_singleton_self _) hp (hq.lt_of_ne he)
    exact hne (h.unique ((win A).mpr ⟨hA,hL⟩) ((win B).mpr ⟨hB,hL'⟩))
  · rintro ⟨h,hz⟩
    obtain ⟨τ,hτ⟩ := h.exists
    obtain ⟨σ,hσ,hr⟩ := realize τ hτ
    refine ⟨σ,hσ,fun γ hγ => ?_⟩
    obtain ⟨T,hT,ht⟩ := right_normal b hp hγ.1
    have he : RightBlock γ = RightBlock σ := by rw [ht,hr,h.unique hT hτ]
    rcases hz with rfl|hz
    · exact program_unique_one hγ.1 hσ.1 he
    apply program_unique_of_phase_kernel hV hγ.1 hσ.1
      (((win γ).mp hγ).2.trans ((win σ).mp hσ).2.symm) he
    intro x hx
    rw [hz x hx,map_zero]

#print axioms right_normal
#print axioms program_iff_on
#print axioms no_overlap_winner
#print axioms no_overlap_unique
end Detector.Marginal
