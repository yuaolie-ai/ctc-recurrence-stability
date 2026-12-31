import MarginalCost

/-! For a pure target, upper bounds for all signed deficits suffice. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
namespace Detector.Marginal
open Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ψ : H} {ρ τ : H →L[ℂ] H} {p d : ℝ} {V U : H ≃ₗᵢ[ℂ] H}

theorem distance_of_deficits (hψ : ‖ψ‖ = 1) (hs : NormalState ρ)
    (h : ∀ v : H, ‖v‖ ≤ 1 → ‖⟪ψ,v⟫‖^2 - (⟪v,ρ v⟫).re ≤ d) :
    distance ψ ρ ≤ d := by
  have hd : 0 ≤ d := by simpa using h 0 (by simp)
  have unit (v : H) (hv : ‖v‖ = 1) :
      |‖⟪ψ,v⟫‖^2 - (⟪v,ρ v⟫).re| ≤ d := by
    refine abs_le.mpr ⟨?_, h v hv.le⟩
    let w := ψ - ⟪v,ψ⟫ • v
    have orth : ⟪v,w⟫ = 0 := by
      simp [w,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hv]
    have dec : ψ = w + ⟪v,ψ⟫ • v := by simp [w]
    have total : ‖w‖^2 + ‖⟪ψ,v⟫‖^2 = 1 := by
      have ht : ‖w + ⟪v,ψ⟫ • v‖^2 = 1 := by rw [← dec,hψ,one_pow]
      rw [add_comm,norm_add_sq (𝕜 := ℂ),inner_smul_left,orth,norm_smul,hv,
        norm_inner_symm (𝕜 := ℂ) v ψ] at ht
      simp only [mul_one, map_zero, mul_zero, add_zero] at ht
      linarith
    by_cases hz : w = 0
    · rw [hz,norm_zero] at total
      linarith [one_test hs hv]
    let u := (‖w‖:ℂ)⁻¹ • w
    have ht := norm_ne_zero_iff.mpr hz
    have hu : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul,norm_inv,Complex.norm_real,norm_norm,inv_mul_cancel₀ ht]
    have ho : ⟪v,u⟫ = 0 := by simp [u,inner_smul_right,orth]
    have hwu : (‖w‖:ℂ) • u = w := smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr ht) _
    have lineq : ‖⟪ψ,u⟫‖ = ‖w‖ := by
      rw [dec,inner_add_left,inner_smul_left,ho,mul_zero,add_zero]
      calc
        _ = ‖⟪(‖w‖:ℂ) • u,u⟫‖ := by rw [hwu]
        _ = _ := by
          rw [inner_smul_left,inner_self_eq_norm_sq_to_K,hu]
          simp
    have hu' := h u hu.le
    rw [lineq] at hu'
    linarith [pair_test hs hv hu ho]
  apply distance_le
  intro v hv
  by_cases hz : v = 0
  · simpa [hz] using hd
  let u := (‖v‖:ℂ)⁻¹ • v
  have ht := norm_ne_zero_iff.mpr hz
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul,norm_inv,Complex.norm_real,norm_norm,inv_mul_cancel₀ ht]
  have heq : (‖v‖:ℂ) • u = v := smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr ht) _
  have hs2 : ‖v‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg v) hv 2
  calc
    _ = |‖⟪ψ,(‖v‖:ℂ) • u⟫‖^2 - (⟪(‖v‖:ℂ) • u,ρ ((‖v‖:ℂ) • u)⟫).re| := by rw [heq]
    _ = ‖v‖^2 * |‖⟪ψ,u⟫‖^2 - (⟪u,ρ u⟫).re| := by
      rw [inner_smul_right,norm_mul,Complex.norm_real,norm_norm,map_smul,
        inner_smul_left,inner_smul_right u (ρ u),Complex.conj_ofReal,
        Complex.re_ofReal_mul,Complex.re_ofReal_mul,mul_pow,← mul_assoc,← sq,
        ← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
    _ ≤ d := (mul_le_of_le_one_left (abs_nonneg _) hs2).trans (unit u hu)

#print axioms distance_of_deficits
end Detector.Marginal
