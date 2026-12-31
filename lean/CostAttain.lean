import CostAttainFill
import CostAttainDeficit
import IndependentPreparation

/-! Attainment for two arbitrary branches with invariant normal states. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
namespace Detector.Marginal
open Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ψ : H} {ρ τ : H →L[ℂ] H} {p d : ℝ} {V U : H ≃ₗᵢ[ℂ] H}

theorem joint_minimum {ι : Type*} (b : HilbertBasis ι ℂ H)
    (hψ : ‖ψ‖ = 1) (hv : ∃ ρ, BranchState V ρ) (hu : ∃ τ, BranchState U τ)
    (hp : 0 ≤ p) (hq : p ≤ 1) :
    IsLeast (jointCosts b V U ψ p) (sInf (jointCosts b V U ψ p)) := by
  let S := jointCosts b V U ψ p
  have realize {R T : H →L[ℂ] H} (hr : BranchState V R) (ht : BranchState U T) :
      distance ψ (mix p R T) ∈ S := by
    obtain ⟨σ,hσ,he⟩ := realize_program b hp hq hr ht
    refine ⟨σ,hσ,?_⟩
    rw [he,singular_distance hψ (normal_mix hp hq hr.1 ht.1),mul_div_cancel_left₀ _
      (by norm_num : (2:ℝ) ≠ 0)]
  have compress {d : ℝ} (hd : d ∈ S) :
      ∃ R T, BranchState V R ∧ BranchState U T ∧ d = distance ψ (mix p R T) := by
    obtain ⟨σ,hσ,rfl⟩ := hd
    obtain ⟨R,T,hr,ht,he⟩ := compress_program b hv hu hp hq hσ
    refine ⟨R,T,hr,ht,?_⟩
    rw [he,singular_distance hψ (normal_mix hp hq hr.1 ht.1),mul_div_cancel_left₀ _
      (by norm_num : (2:ℝ) ≠ 0)]
  have hb : BddBelow S := by
    refine ⟨0,?_⟩
    intro d hd
    obtain ⟨R,T,_,_,rfl⟩ := compress hd
    exact (abs_nonneg _).trans (test_le ψ _ 0 (by simp))
  obtain ⟨r,hr⟩ := hv
  obtain ⟨t,ht⟩ := hu
  obtain ⟨s,_,hs,hm⟩ := exists_seq_tendsto_sInf (show S.Nonempty from
    ⟨_,realize hr ht⟩) hb
  choose R T hR hT he using fun n => compress (hm n)
  let L := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨A,f,hA,hf,hf'⟩ := fill_branch L hR
  obtain ⟨B,g,hB,hg,hg'⟩ := fill_branch L hT
  have htend : Tendsto s L (𝓝 (sInf S)) := hs.mono_left (Ultrafilter.of_le _)
  have hle : distance ψ (mix p A B) ≤ sInf S := by
    apply distance_of_deficits hψ (normal_mix hp hq hA.1 hB.1)
    intro x hx
    rw [mix_re]
    refine le_trans (sub_le_sub_left (add_le_add
      (mul_le_mul_of_nonneg_left (hf' x) (sub_nonneg.mpr hq))
      (mul_le_mul_of_nonneg_left (hg' x) hp)) _) ?_
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds.sub
      (((hf x).const_mul (1-p)).add ((hg x).const_mul p))) htend
    apply Filter.Eventually.of_forall
    intro n
    dsimp only
    rw [he,← mix_re]
    exact (le_abs_self _).trans (test_le ψ _ x hx)
  have hmem := realize hA hB
  refine ⟨?_,fun _ hm => csInf_le hb hm⟩
  exact (le_antisymm hle (csInf_le hb hmem)) ▸ hmem

#print axioms joint_minimum
end Detector.Marginal
