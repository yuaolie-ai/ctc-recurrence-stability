import LatResolventNormal

/-! Pull back the nonzero bounded-resolvent spectrum to the actual
unbounded spectrum. The pole at zero is explicitly excluded. -/
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
namespace Detector.Spectral
open Detector.Generator Detector.Stone
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {K : H → H → Prop}

def energy (z : ℂ) : ℝ := ((z⁻¹-1)/Complex.I).re

/-- Invert zI-R using an everywhere-defined inverse B of K-w.
The calculation also verifies surjectivity, hence both inverse identities. -/
theorem invert_res (hk : AdjGraph K) (P : Reg K 1) {z w : ℂ} (hn : z ≠ 0)
    (he : (1 + Complex.I*w) * z = 1) (B : H →L[ℂ] H)
    (hB : ∀ x y, K x y ↔ B (y - w • x) = x) :
    IsUnit (algebraMap ℂ (H →L[ℂ] H) z - P.R) := by
  rw [Algebra.algebraMap_eq_smul_one]
  let A := z • (1 : H →L[ℂ] H) - P.R
  let c := z * Complex.I
  have hc : c ≠ 0 := mul_ne_zero hn Complex.I_ne_zero
  have hcw : c*w = 1-z := by
    dsimp only [c]
    linear_combination he
  have factor (x y : H) :
      z • (x + Complex.I • y) - x = c • (y - w • x) := by
    rw [smul_add,smul_sub,smul_smul,smul_smul,hcw,sub_smul,one_smul]
    change z • x + c • y - x = _
    abel
  have ha (x : H) : A x = c • (P.B x - w • P.R x) := by
    rw [← factor,reg_eq]
    rfl
  have onto : Function.Surjective A := by
    intro y
    let v := y + w • B y
    have hg : K (B y) v := (hB _ _).mpr (by rw [show v = y + w • B y from rfl,
      add_sub_cancel_right])
    refine ⟨c⁻¹ • (B y + Complex.I • v),?_⟩
    rw [map_smul]
    change c⁻¹ • (z • (B y + Complex.I • v) - P.R (B y + Complex.I • v)) = y
    rw [reg_solve hk P hg,factor,show v = y + w • B y from rfl,add_sub_cancel_right,
      inv_smul_smul₀ hc]
  let L := z⁻¹ • ((1 : H →L[ℂ] H) + c⁻¹ • B)
  have left (x : H) : L (A x) = x := by
    have heq : B (A x) = c • P.R x := by
      rw [ha,map_smul,(hB _ _).mp (P.graph x)]
    change z⁻¹ • (A x + c⁻¹ • B (A x)) = x
    rw [heq,inv_smul_smul₀ hc]
    change z⁻¹ • (z • x - P.R x + P.R x) = x
    rw [sub_add_cancel,inv_smul_smul₀ hn]
  have hl : L * A = 1 := ContinuousLinearMap.ext left
  have hr : A * L = 1 := by
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := onto y
    rw [ContinuousLinearMap.mul_apply,left,ContinuousLinearMap.one_apply]
  exact (Units.mk A L hr hl).isUnit

variable [CompleteSpace H]

theorem spec_pull (hk : AdjGraph K) (hu : ∀ y, K 0 y → y = 0) (P : Reg K 1)
    {z : ℂ} (hz : z ∈ spectrum ℂ P.R) (hn : z ≠ 0) :
    (energy z:ℂ) ∈ spec K ∧ ((1:ℂ)+Complex.I*(energy z:ℂ))*z=1 := by
  let w := (z⁻¹-1)/Complex.I
  have he : (1 + Complex.I*w) * z = 1 := by
    rw [show w = (z⁻¹-1)/Complex.I from rfl,
      mul_div_cancel₀ _ Complex.I_ne_zero,add_sub_cancel,inv_mul_cancel₀ hn]
  have hw : w ∈ spec K := by
    rintro ⟨B,hB⟩
    exact (spectrum.mem_iff.mp hz) (invert_res hk P hn he B hB)
  have hu' : w = (energy z:ℂ) := spec_real hk hu hw
  rw [← hu']
  exact ⟨hw,he⟩

#print axioms invert_res
#print axioms spec_pull
end Detector.Spectral
