import OptimalCertificateBlocks

/-! A rank-one certificate for the exact cost and uniqueness of both
diagonal controller blocks. No constraint of zero off-diagonal coherence
is imposed on the admissible joint states. -/
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
namespace Detector.Marginal
open Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type*} (b : HilbertBasis ι ℂ H)
  {ψ v : H} {τ : H →L[ℂ] H} {p d : ℝ}
  {V U : H ≃ₗᵢ[ℂ] H} {z : ℂ}

omit [CompleteSpace H] in
private theorem cert_deficit (hv : ‖v‖ = 1)
    (he : rankOne ψ v - mix p (rankOne v) τ v = (d:ℂ) • v) :
    ‖⟪ψ,v⟫‖^2 - ((1-p)*1 + p*(⟪v,τ v⟫).re) = d := by
  have hh := congrArg (fun y : H => (⟪v,y⟫).re) he
  dsimp only at hh
  rw [inner_sub_right,Complex.sub_re,pure_test,mix_re,pure_test,inner_smul_right,
      Complex.re_ofReal_mul,inner_self_eq_norm_sq_to_K,hv] at hh
  simpa using hh

theorem optimal_certificate (hψ : ‖ψ‖ = 1) (hv : ‖v‖ = 1)
    (hV : ∀ x, V x = z • x) (hp : 0 < p) (hq : p ≤ 1) (hd : 0 ≤ d)
    (hn : ⟪ψ,v⟫ ≠ 0) (hτ : BranchState U τ)
    (he : rankOne ψ v - mix p (rankOne v) τ v = (d:ℂ) • v)
    (hmax : ∀ R, BranchState U R → (⟪v,R v⟫).re ≤ (⟪v,τ v⟫).re)
    (huniq : ∀ R, BranchState U R → R v = τ v → R = τ) :
    IsLeast (jointCosts b V U ψ p) d ∧
    ∀ σ, ProgramState b V U p σ → singularNorm (rankOne ψ - dataMargin σ)/2 ≤ d →
      LeftBlock σ = ((1-p:ℝ):ℂ) • rankOne v ∧ RightBlock σ = (p:ℂ) • τ := by
  have hr : BranchState V (rankOne v) :=
    ⟨normal_pure hv,fun x => by rw [hV,hV,map_smul]⟩
  have hm : d ∈ jointCosts b V U ψ p := by
    obtain ⟨σ,hσ,hm⟩ := realize_program b hp.le hq hr hτ
    have hs := normal_mix hp.le hq hr.1 hτ.1
    refine ⟨σ,hσ,?_⟩
    rw [hm,singular_distance hψ hs,ray_value hψ hv hs hd hn he]
    ring
  have test (R T : H →L[ℂ] H) (hR : NormalState R) (hT : BranchState U T) :
      d ≤ ‖⟪ψ,v⟫‖^2 - (⟪v,mix p R T v⟫).re := by
    rw [mix_re,← cert_deficit hv he]
    exact sub_le_sub_left (add_le_add
      (mul_le_mul_of_nonneg_left (one_test hR hv) (sub_nonneg.mpr hq))
      (mul_le_mul_of_nonneg_left (hmax T hT) hp.le)) _
  refine ⟨⟨hm,?_⟩,?_⟩
  · rintro _ ⟨σ,hσ,rfl⟩
    obtain ⟨R,T,hR,hT,hM⟩ := compress_program b ⟨_,hr⟩ ⟨_,hτ⟩ hp.le hq hσ
    rw [hM,singular_distance hψ (normal_mix hp.le hq hR.1 hT.1),
      mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact (test R T hR.1 hT).trans ((le_abs_self _).trans (test_le ψ _ v hv.le))
  intro σ hσ hcost
  obtain ⟨R,T,hR,hT,hL,hB⟩ := compress_blocks b ⟨_,hr⟩ ⟨_,hτ⟩ hp.le hq hσ
  have hM : dataMargin σ = mix p R T := by rw [dataMargin,hL,hB,mix]
  have hs := normal_mix hp.le hq hR.1 hT.1
  rw [hM,singular_distance hψ hs,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hcost
  have active : ‖⟪ψ,v⟫‖^2 - (⟪v,mix p R T v⟫).re = d :=
    le_antisymm (((le_abs_self _).trans (test_le ψ _ v hv.le)).trans hcost) (test R T hR.1 hT)
  have left : ((1-p:ℝ):ℂ) • R = ((1-p:ℝ):ℂ) • rankOne v := by
    rcases hq.eq_or_lt with h|h
    · simp [h]
    have h1 : (⟪v,R v⟫).re = 1 := by
      apply le_antisymm (one_test hR.1 hv)
      apply (mul_le_mul_left (sub_pos.mpr h)).mp
      have hi := mul_le_mul_of_nonneg_left (hmax T hT) hp.le
      rw [mix_re] at active
      linarith only [hi,active,cert_deficit hv he]
    rw [one_pure hv hR.1 h1]
  have right : T = τ := by
    apply huniq T hT
    have hh := ray_rigid hψ hv hs hcost active
    have eq := sub_right_inj.mp (hh.trans he.symm)
    unfold mix at eq
    rw [left,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,add_right_inj,
        ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply] at eq
    exact smul_right_injective H (Complex.ofReal_ne_zero.mpr hp.ne') eq
  exact ⟨hL.trans left, by rw [hB,right]⟩

#print axioms optimal_certificate
end Detector.Marginal
