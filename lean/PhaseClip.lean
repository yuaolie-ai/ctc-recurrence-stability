import PhaseAtoms

open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 170000
namespace Detector.Marginal
open Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U V : H ≃ₗᵢ[ℂ] H} {ψ : H}

variable (U : H ≃ₗᵢ[ℂ] H) (ψ : H) (J : Finset ℂ) (s : ℝ)

/-- Lower every active phase amplitude to the common level s. -/
def clipped := ψ - ∑ i ∈ J, ((atom U ψ i - s : ℝ):ℂ) • axis U ψ i

theorem clipped_pair (hψ : ‖ψ‖ = 1) :
    ⟪ψ,clipped U ψ J s⟫ =
      ((1 - ∑ i ∈ J, (atom U ψ i - s)*atom U ψ i : ℝ):ℂ) := by
  rw [clipped,inner_sub_right,inner_self_eq_norm_sq_to_K,hψ,inner_sum]
  simp only [inner_smul_right,axis_pair,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_sum,Complex.ofReal_mul]
  simp

theorem clipped_active {i : ℂ} (hi : i ∈ J) (x : H) (hx : U x = i • x) :
    ⟪x,clipped U ψ J s⟫ = (s:ℂ) * ⟪x,axis U ψ i⟫ := by
  rw [clipped,inner_sub_right,inner_sum,Finset.sum_eq_single_of_mem i hi]
  · rw [inner_smul_right,(axis_spec U ψ i).2.2 _ hx,Complex.ofReal_sub]
    ring
  · intro j _ h
    rw [inner_smul_right,phase_orth hx (axis_spec U ψ j).1 h.symm,mul_zero]

theorem clipped_inactive {i : ℂ} (hi : i ∉ J) (x : H) (hx : U x = i • x) :
    ⟪x,clipped U ψ J s⟫ = ⟪x,ψ⟫ := by
  rw [clipped,inner_sub_right,inner_sum,sub_eq_self]
  apply Finset.sum_eq_zero
  intro j hj
  rw [inner_smul_right,phase_orth hx (axis_spec U ψ j).1
    (fun h => hi (h.symm ▸ hj)),mul_zero]

theorem atom_bessel (hψ : ‖ψ‖ = 1) : ∑ i ∈ J, atom U ψ i^2 ≤ 1 := by
  let v := clipped U ψ J 0
  have hp : ⟪ψ,v⟫ = ((1 - ∑ i ∈ J, atom U ψ i ^ 2:ℝ):ℂ) := by
    simpa only [sub_zero,sq] using clipped_pair U ψ J 0 hψ
  have hd : ⟪v,v⟫ = ⟪ψ,v⟫ := by
    change ⟪ψ - ∑ i ∈ J, ((atom U ψ i - 0 : ℝ):ℂ) • axis U ψ i,v⟫ = _
    rw [inner_sub_left,sum_inner,sub_eq_self]
    apply Finset.sum_eq_zero
    intro i hi
    rw [inner_smul_left,show ⟪axis U ψ i,v⟫ = 0 by
      simpa only [Complex.ofReal_zero,zero_mul] using
        clipped_active U ψ J 0 hi _ (axis_spec U ψ i).1,mul_zero]
  have h : 0 ≤ ⟪v,v⟫.re := inner_self_nonneg (𝕜 := ℂ)
  rw [hd,hp,Complex.ofReal_re] at h
  exact sub_nonneg.mp h

theorem clipped_bound (hs : 0 < s) (hJ : ∀ i, i ∈ J ↔ s < atom U ψ i)
    (x : H) (z : ℂ) (hx : ‖x‖ = 1) (hz : U x = z • x) :
    ‖⟪x,clipped U ψ J s⟫‖ ≤ s := by
  by_cases h : z ∈ J
  · rw [clipped_active U ψ J s h x hz,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hs]
    apply mul_le_of_le_one_right hs.le
    simpa only [hx,(axis_spec U ψ z).2.1 (hs.trans ((hJ z).mp h)),one_mul] using
      norm_inner_le_norm (𝕜 := ℂ) x (axis U ψ z)
  rw [clipped_inactive U ψ J s h x hz,(eigPart_spec U ψ z).2 x hz]
  exact (norm_inner_le_norm _ _).trans (by rw [hx,one_mul]; exact le_of_not_gt (mt (hJ z).mpr h))

#print axioms clipped_pair
#print axioms clipped_active
#print axioms clipped_inactive
#print axioms atom_bessel
#print axioms clipped_bound
end Detector.Marginal
