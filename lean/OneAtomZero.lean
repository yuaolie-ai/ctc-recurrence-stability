import OneAtom

/-! No phase has overlap with the target. An invariant normal state may
still exist on its orthogonal complement. In that case every such state
is a valid optimal on branch. -/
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

/-- Blockwise version of BlockPreparation.realize_program. -/
theorem realize_blocks {ρ τ : H →L[ℂ] H} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hρ : BranchState V ρ) (hτ : BranchState U τ) :
    ∃ σ, ProgramState b V U p σ ∧ LeftBlock σ = ((1-p:ℝ):ℂ) • ρ ∧ RightBlock σ = (p:ℂ) • τ := by
  let A := ((1-p:ℝ):ℂ) • ρ
  let B := (p:ℂ) • τ
  obtain ⟨hs,hn,ht⟩ := (density_iff b).mpr hρ.1
  obtain ⟨hs',hn',ht'⟩ := (density_iff b).mpr hτ.1
  refine ⟨diagJoint A B,⟨?_,?_,?_,?_,?_⟩,rfl,rfl⟩
  · intro x y
    change ⟪pair (A (x false)) (B (x true)),y⟫ = ⟪x,pair (A (y false)) (B (y true))⟫
    simp only [inner_split,fst,snd,A,B,ContinuousLinearMap.smul_apply,inner_smul_left,
      inner_smul_right,Complex.conj_ofReal,hs,hs']
  · intro x
    change 0 ≤ (⟪x,pair (A (x false)) (B (x true))⟫).re
    simp only [inner_split,fst,snd,A,B,ContinuousLinearMap.smul_apply,inner_smul_right,
      Complex.add_re,Complex.re_ofReal_mul]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp') (hn _)) (mul_nonneg hp (hn' _))
  · change HasSum (fun i => (⟪b i,A (b i)⟫).re) (1-p)
    simp only [A,ContinuousLinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul]
    simpa only [mul_one] using ht.mul_left (1-p)
  · change HasSum (fun i => (⟪b i,B (b i)⟫).re) p
    simp only [B,ContinuousLinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul]
    simpa only [mul_one] using ht'.mul_left p
  · intro x
    change pair (V (A (x false))) (U (B (x true))) =
      pair (A (V (x false))) (B (U (x true)))
    simp only [A,B,ContinuousLinearMap.smul_apply,map_smul,hρ.2,hτ.2]


theorem no_atom_kill (ha : ∀ i, atom U ψ i = 0)
    {τ : H →L[ℂ] H} (hτ : BranchState U τ) : τ ψ = 0 := by
  have hc : (⟪ψ,τ ψ⟫).re ≤ 0 := by
    apply invariant_cap hτ
    intro x i _ he
    have hh : ⟪x,ψ⟫ = 0 := by
      by_contra hn
      exact (atom_detect he hn).ne' (ha i)
    simp [hh]
  obtain ⟨_,e,_⟩ := exists_hilbertBasis ℂ H
  obtain ⟨hs,hp,_⟩ := (density_iff e).mpr hτ.1
  obtain ⟨A,hA,hr⟩ := operator_root τ hs hp
  have hh := le_antisymm hc (hp ψ)
  rw [← hr,← hA] at hh
  have hz : ‖A ψ‖^2 = 0 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).trans hh
  rw [← hr,norm_eq_zero.mp (sq_eq_zero_iff.mp hz),map_zero]

theorem no_atom_mix (hψ : ‖ψ‖ = 1) (hp : 0 < p) (hq : p ≤ 1)
    (ha : ∀ i, atom U ψ i = 0) {τ : H →L[ℂ] H} (hτ : BranchState U τ) :
    singularNorm (rankOne ψ - mix p (rankOne ψ) τ)/2 = p := by
  have he : ⟪ψ,ψ⟫ = 1 := by rw [inner_self_eq_norm_sq_to_K,hψ]; simp
  have hs := normal_mix hp.le hq (normal_pure hψ) hτ.1
  rw [singular_distance hψ hs,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply ray_value hψ hψ hs hp.le (by rw [he]; exact one_ne_zero)
  have hr : rankOne ψ ψ = ψ := by
    change ⟪ψ,ψ⟫ • ψ = ψ
    rw [he,one_smul]
  rw [mix,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply,no_atom_kill ha hτ,hr,smul_zero,add_zero,
    Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul,sub_sub_cancel]

theorem no_atom (hψ : ‖ψ‖ = 1) (hV : ∀ x, V x = z • x)
    (hU : ∃ τ, BranchState U τ) (hp : 0 < p) (hq : p ≤ 1)
    (ha : ∀ i, atom U ψ i = 0) :
    IsLeast (jointCosts b V U ψ p) p ∧
    (∀ σ, ProgramState b V U p σ →
      (singularNorm (rankOne ψ - dataMargin σ)/2 ≤ p ↔
        LeftBlock σ = ((1-p:ℝ):ℂ) • rankOne ψ)) ∧
    ∀ τ, BranchState U τ → ∃ σ, ProgramState b V U p σ ∧
      LeftBlock σ = ((1-p:ℝ):ℂ) • rankOne ψ ∧ RightBlock σ = (p:ℂ) • τ ∧
      singularNorm (rankOne ψ - dataMargin σ)/2 = p := by
  have hr : BranchState V (rankOne ψ) :=
    ⟨normal_pure hψ,fun x => by rw [hV,hV,map_smul]⟩
  have bound (R T : H →L[ℂ] H) (hR : NormalState R) (hT : BranchState U T) :
      1 - (1-p)*(⟪ψ,R ψ⟫).re ≤ singularNorm (rankOne ψ - mix p R T)/2 := by
    rw [singular_distance hψ (normal_mix hp.le hq hR hT.1),
      mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    have hh := (le_abs_self _).trans (test_le ψ (mix p R T) ψ hψ.le)
    rw [mix_re,no_atom_kill ha hT,inner_zero_right,inner_self_eq_norm_sq_to_K,hψ] at hh
    simpa using hh
  have attain (τ : H →L[ℂ] H) (hτ : BranchState U τ) :
      ∃ σ, ProgramState b V U p σ ∧ LeftBlock σ = ((1-p:ℝ):ℂ) • rankOne ψ ∧
        RightBlock σ = (p:ℂ) • τ ∧ singularNorm (rankOne ψ - dataMargin σ)/2 = p := by
    obtain ⟨σ,hσ,hl,ht⟩ := realize_blocks b hp.le hq hr hτ
    refine ⟨σ,hσ,hl,ht,?_⟩
    rw [dataMargin,hl,ht]
    exact no_atom_mix hψ hp hq ha hτ
  refine ⟨⟨?_,?_⟩,?_,attain⟩
  · obtain ⟨τ,hτ⟩ := hU
    obtain ⟨σ,hσ,_,_,he⟩ := attain τ hτ
    exact ⟨σ,hσ,he.symm⟩
  · rintro _ ⟨σ,hσ,rfl⟩
    obtain ⟨R,T,hR,hT,he⟩ := compress_program b ⟨_,hr⟩ hU hp.le hq hσ
    rw [he]
    apply le_trans _ (bound R T hR.1 hT)
    linarith only [mul_le_mul_of_nonneg_left (one_test hR.1 hψ) (sub_nonneg.mpr hq)]
  · intro σ hσ
    obtain ⟨R,T,hR,hT,hl,ht⟩ := compress_blocks b ⟨_,hr⟩ hU hp.le hq hσ
    constructor
    · intro hd
      rcases hq.eq_or_lt with h|h
      · simpa [h] using hl
      have hM : dataMargin σ = mix p R T := by rw [dataMargin,hl,ht,mix]
      rw [hM] at hd
      have hz : (⟪ψ,R ψ⟫).re = 1 := by
        apply le_antisymm (one_test hR.1 hψ)
        apply (mul_le_mul_left (sub_pos.mpr h)).mp
        linarith only [(bound R T hR.1 hT).trans hd]
      rw [hl,one_pure hψ hR.1 hz]
    · intro h
      rw [dataMargin,h,ht]
      exact (no_atom_mix hψ hp hq ha hT).le

#print axioms realize_blocks
#print axioms no_atom_kill
#print axioms no_atom_mix
#print axioms no_atom
end Detector.Marginal
