import PhaseToleranceTrace

/-! Unitary pushforward, mixed-state witnesses and attainable costs.
All states are normal densities on the original Hilbert space. -/
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
namespace Detector.Tolerance
open Detector.Return Detector.Trial Detector.Marginal Detector.Resonant
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {x y : H} {z w : ℂ} {U : H ≃ₗᵢ[ℂ] H} {σ ρ : H →L[ℂ] H}
set_option maxHeartbeats 1000000

def evolve (U : H ≃ₗᵢ[ℂ] H) (σ : H →L[ℂ] H) : H →L[ℂ] H :=
  U.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (σ.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem evolve_apply (U : H ≃ₗᵢ[ℂ] H) (σ : H →L[ℂ] H) (v : H) :
    evolve U σ v = U (σ (U.symm v)) := rfl

def residual (U : H ≃ₗᵢ[ℂ] H) (σ : H →L[ℂ] H) :=
  singularNorm (evolve U σ - σ) / 2

theorem normal_evolve (U : H ≃ₗᵢ[ℂ] H) (h : NormalState σ) :
    NormalState (evolve U σ) := by
  obtain ⟨hs,ι,hi,p,e,hp,ht,he,hv⟩ := h
  refine ⟨?_,ι,hi,p,fun i => U (e i),hp,ht,fun i => (U.norm_map _).trans (he i),?_⟩
  · intro v u
    rw [← U.apply_symm_apply u, ← U.apply_symm_apply v]
    simp only [evolve_apply,U.symm_apply_apply,U.inner_map_map,hs]
  · intro v
    apply (U.toContinuousLinearEquiv.toContinuousLinearMap.hasSum (hv (U.symm v))).congr_fun
    intro i
    have h₁ := U.inner_map_map (e i) (U.symm v)
    rw [U.apply_symm_apply] at h₁
    rw [map_smul,map_smul,h₁]
    rfl

private theorem eigenphase (hx : ‖x‖ = 1) (hux : U x = z • x) :
    ‖z‖ = 1 := by
  have h := U.norm_map x
  rwa [hux,norm_smul,hx,mul_one] at h

private theorem eigen_inner (hx : ‖x‖ = 1) (hux : U x = z • x) (v : H) :
    ⟪x,U v⟫ = z * ⟪x,v⟫ := by
  have hz : z * conj z = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,eigenphase hx hux]
    norm_num
  rw [← U.inner_map_map x v,hux,inner_smul_left,← mul_assoc,hz,one_mul]

theorem evolve_entry (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hux : U x = z • x) (huy : U y = w • y) (σ : H →L[ℂ] H) :
    ⟪x,evolve U σ y⟫ = (z * conj w) * ⟪x,σ y⟫ := by
  have hi : U.symm y = conj w • y := by
    apply U.injective
    rw [U.apply_symm_apply,U.map_smul,huy,smul_smul,Complex.conj_mul',eigenphase hy huy]
    simp
  rw [evolve_apply,eigen_inner hx hux,hi,map_smul,inner_smul_right,mul_assoc]

/-- The interference block alone picks up the relative phase. -/
theorem evolve_cross (hux : U x = z • x) (huy : U y = w • y) (c : ℂ) :
    evolve U (cross x y c) = cross x y (z*conj w*c) := by
  apply ContinuousLinearMap.ext
  intro v
  have hx := U.inner_map_map x (U.symm v)
  have hy := U.inner_map_map y (U.symm v)
  rw [U.apply_symm_apply,hux,inner_smul_left] at hx
  rw [U.apply_symm_apply,huy,inner_smul_left] at hy
  rw [evolve_apply,cross_apply,cross_apply,← hx,← hy]
  simp only [map_add,map_smul,hux,huy,map_mul,starRingEnd_self_apply]
  module

theorem plus_decomp (x y : H) :
    rankOne (plus x y) = mixture x y + cross x y (1/2) := by
  apply ContinuousLinearMap.ext
  intro v
  have hs : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1/2 := by
    rw [← mul_inv,← sq,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  change ⟪plus x y,v⟫ • plus x y = mixture x y v + cross x y (1/2) v
  rw [plus,inner_smul_left,map_inv₀,Complex.conj_ofReal,mul_smul,← mul_smul,
    smul_smul,mul_right_comm,hs]
  simp only [mixture_apply,projection_apply,cross_apply,inner_add_left,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,map_div₀,map_one,map_ofNat]
  module

/-- A fraction r of the target, the rest the incoherent mixture. -/
def blend (x y : H) (r : ℝ) := mix r (mixture x y) (rankOne (plus x y))

theorem blend_eq (x y : H) (r : ℝ) :
    blend x y r = mixture x y + cross x y ((r:ℂ)/2) := by
  rw [blend,mix,plus_decomp]
  simp only [cross,Complex.ofReal_sub,Complex.ofReal_one,map_div₀,map_one,map_ofNat,
    Complex.conj_ofReal]
  module

theorem blend_diff (x y : H) (r : ℝ) :
    rankOne (plus x y) - blend x y r = cross x y (((1-r)/2:ℝ):ℂ) := by
  rw [blend_eq,plus_decomp]
  simp only [cross,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_sub,Complex.ofReal_one,
    map_div₀,map_sub,map_one,map_ofNat,Complex.conj_ofReal]
  module

theorem blend_evolution (hux : U x = z • x) (huy : U y = w • y) (r : ℝ) :
    evolve U (blend x y r) - blend x y r =
    cross x y ((z*conj w - 1)*((r:ℂ)/2)) := by
  have h (c : ℂ) : evolve U (mixture x y + cross x y c) =
      mixture x y + evolve U (cross x y c) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [evolve_apply,ContinuousLinearMap.add_apply,map_add,
      mixture_fixed hux huy,U.apply_symm_apply]
  rw [blend_eq,h,evolve_cross hux huy]
  simp only [cross,map_sub,map_one,map_mul]
  module

variable [CompleteSpace H]
theorem diff_lower (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x,y⟫ = 0)
    (hr : NormalState ρ) (hs : NormalState σ) :
    ‖⟪x,ρ y⟫ - ⟪x,σ y⟫‖ ≤ singularNorm (ρ - σ)/2 := by
  rw [← inner_sub_right]
  apply matrix_lower hx hy hxy (mixed_difference hr hs)
  intro u v
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,inner_sub_left,
    inner_sub_right,hr.1,hs.1]

theorem residual_lower (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x,y⟫ = 0)
    (hux : U x = z • x) (huy : U y = w • y) (hs : NormalState σ) :
    ‖z * conj w - 1‖ * ‖⟪x,σ y⟫‖ ≤ residual U σ := by
  have h := diff_lower hx hy hxy (normal_evolve U hs) hs
  rwa [evolve_entry hx hy hux huy,← sub_one_mul,norm_mul] at h

theorem cost_lower (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x,y⟫ = 0)
    (hs : NormalState σ) :
    1/2 - ‖⟪x,σ y⟫‖ ≤ singularNorm (rankOne (plus x y) - σ) / 2 := by
  have h := diff_lower hx hy hxy (normal_pure (orthonormal_pair hx hy hxy).1) hs
  have hm : ⟪x,rankOne (plus x y) y⟫ = 1/2 := by
    rw [plus_decomp,ContinuousLinearMap.add_apply,inner_add_right,cross_entry hx hy hxy]
    simp [mixture_apply,projection_apply,inner_add_right,inner_smul_right,hxy]
  rw [hm] at h
  have hn : ‖(1/2:ℂ)‖ = 1/2 := by rw [norm_div,norm_one,Complex.norm_ofNat]
  exact le_trans (by rw [←hn]; exact norm_sub_norm_le _ _) h

/-- Exact distance and exact recurrence residual of the entire feasible segment. -/
theorem blend_laws (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x,y⟫ = 0)
    (hux : U x = z • x) (huy : U y = w • y) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    NormalState (blend x y r) ∧
    residual U (blend x y r) = ‖z*conj w - 1‖/2 * r ∧
    singularNorm (rankOne (plus x y) - blend x y r)/2 = (1-r)/2 := by
  refine ⟨normal_mix hr hr' (normal_trial hx hy) (normal_pure (orthonormal_pair hx hy hxy).1),?_,?_⟩
  · rw [residual,blend_evolution hux huy,(cross_exact hx hy hxy _).2,norm_mul,norm_div,
      Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
    ring
  · rw [blend_diff,(cross_exact hx hy hxy _).2,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]

#print axioms normal_evolve
#print axioms diff_lower
#print axioms residual_lower
#print axioms cost_lower
#print axioms blend_laws
end Detector.Tolerance
