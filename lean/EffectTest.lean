import TwoLimits

/-! Positive effects and a pure input. A single rank-one test can match
the pure input's probability while decreasing every competing probability.
The result holds in arbitrary dimension. -/
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
namespace Detector.Return

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem effect_cs (S : H →L[ℂ] H)
    (hp : ∀ v, 0 ≤ (⟪v,S v⟫).re) (hs : ∀ v w, ⟪S v,w⟫ = ⟪v,S w⟫)
    (ψ : H) (r : ℝ) (hr : 0 < r) (he : ⟪ψ,S ψ⟫ = (r:ℂ)) (x : H) :
    ‖⟪S ψ,x⟫‖^2 ≤ r * (⟪x,S x⟫).re := by
  let z := ⟪S ψ,x⟫
  let y := (r:ℂ) • x - z • ψ
  have h₁ : ⟪ψ,S y⟫ = 0 := by
    rw [show y = (r:ℂ) • x - z • ψ from rfl,map_sub,map_smul,map_smul,
      inner_sub_right,inner_smul_right,inner_smul_right,he,← hs, mul_comm]
    exact sub_self _
  have h₂ : ⟪x,S y⟫ = (r:ℂ) * ⟪x,S x⟫ - (‖z‖^2:ℝ) := by
    rw [show y = (r:ℂ) • x - z • ψ from rfl,map_sub,map_smul,map_smul,
      inner_sub_right,inner_smul_right,inner_smul_right]
    have hx : ⟪x,S ψ⟫ = conj z := (inner_conj_symm _ _).symm
    rw [hx,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have h₃ := hp y
  have h₄ : ⟪y,S y⟫ = (r:ℂ) * ⟪x,S y⟫ := by
    change ⟪(r:ℂ) • x - z • ψ,S y⟫ = _
    rw [inner_sub_left,inner_smul_left,inner_smul_left,h₁,mul_zero,
      sub_zero,Complex.conj_ofReal]
  rw [h₄,h₂,Complex.re_ofReal_mul,Complex.sub_re,
    Complex.re_ofReal_mul,Complex.ofReal_re] at h₃
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h₃ hr)

private theorem effect_rank_one (S : H →L[ℂ] H)
    (hp : ∀ v, 0 ≤ (⟪v,S v⟫).re ∧ (⟪v,S v⟫).re ≤ ‖v‖^2)
    (hs : ∀ v w, ⟪S v,w⟫ = ⟪v,S w⟫) (ψ : H) :
    ∃ u : H, ‖u‖ ≤ 1 ∧ ‖⟪u,ψ⟫‖^2 = (⟪ψ,S ψ⟫).re ∧ ∀ x, ‖⟪u,x⟫‖^2 ≤ (⟪x,S x⟫).re := by
  let r := (⟪ψ,S ψ⟫).re
  have h₀ : 0 ≤ r := (hp ψ).1
  rcases h₀.eq_or_lt with hr|hr
  · refine ⟨0,by simp,?_,fun x => ?_⟩
    · simpa using hr
    · simpa using (hp x).1
  have he : ⟪ψ,S ψ⟫ = (r:ℂ) := by
    have h := congrArg Complex.im (inner_conj_symm (S ψ) ψ)
    rw [hs,Complex.conj_im] at h
    exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)
  let u := (Real.sqrt r : ℂ)⁻¹ • S ψ
  have hu (x : H) : ‖⟪u,x⟫‖^2 = r⁻¹ * ‖⟪S ψ,x⟫‖^2 := by
    dsimp only [u]
    rw [inner_smul_left,norm_mul,map_inv₀,Complex.conj_ofReal,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg r),mul_pow,inv_pow,Real.sq_sqrt hr.le]
  have hle (x : H) : ‖⟪u,x⟫‖^2 ≤ (⟪x,S x⟫).re := by
    rw [hu,← div_eq_inv_mul]
    exact (div_le_iff₀ hr).mpr (by
      rw [mul_comm]
      exact effect_cs S (fun v => (hp v).1) hs ψ r hr he x)
  have hnorm : ‖u‖ ≤ 1 := by
    have hb := (hle u).trans (hp u).2
    rw [inner_self_eq_norm_sq_to_K, norm_pow] at hb
    change ((‖(‖u‖:ℂ)‖ ^ 2)^2) ≤ ‖u‖^2 at hb
    rw [Complex.norm_real, norm_norm] at hb
    by_contra! hn
    have ht := one_lt_pow₀ hn (by decide : 2 ≠ 0)
    nlinarith
  refine ⟨u,hnorm,?_,hle⟩
  rw [hu,hs,he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,sq,inv_mul_cancel_left₀ hr.ne']
  rfl

theorem effect_test [CompleteSpace H] (B : H →L[ℂ] H)
    (h : ∀ v, 0 ≤ (⟪v,B v⟫).re ∧ (⟪v,B v⟫).re ≤ ‖v‖^2) (ψ : H) :
    ∃ u : H, ‖u‖ ≤ 1 ∧ ‖⟪u,ψ⟫‖^2 = (⟪ψ,B ψ⟫).re ∧
      ∀ x, ‖⟪u,x⟫‖^2 ≤ (⟪x,B x⟫).re := by
  let S := ((1/2 : ℝ):ℂ) • (B + ContinuousLinearMap.adjoint B)
  have hs (v w : H) : ⟪S v,w⟫ = ⟪v,S w⟫ := by
    simp only [S,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
      inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,
      Complex.conj_ofReal,ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right,add_comm]
  have he (v : H) : (⟪v,S v⟫).re = (⟪v,B v⟫).re := by
    have ha : (⟪B v,v⟫).re = (⟪v,B v⟫).re := by
      rw [← inner_conj_symm (B v) v,Complex.conj_re]
    dsimp only [S]
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
      inner_smul_right,inner_add_right,ContinuousLinearMap.adjoint_inner_right,
      Complex.re_ofReal_mul,Complex.add_re,ha]
    ring
  have hS (v : H) : 0 ≤ (⟪v,S v⟫).re ∧ (⟪v,S v⟫).re ≤ ‖v‖^2 := by
    rw [he]
    exact h v
  simpa only [he] using effect_rank_one S hS hs ψ

#print axioms effect_test
end Detector.Return
end
