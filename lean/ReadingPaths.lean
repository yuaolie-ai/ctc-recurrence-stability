import PhaseTolerance
import LatticeNecBase
import EnergySelection

open scoped ComplexInnerProductSpace ComplexConjugate
open Detector Detector.Return Detector.Trial Detector.Resonant Detector.Tolerance Detector.Spectral
open Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
namespace Detector.Reading
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {x y : H} {U : H ≃ₗᵢ[ℂ] H}

def ph (a : ℝ) := Complex.exp ((a:ℂ) * Complex.I)

theorem ph_unit (a : ℝ) : ‖ph a‖ = 1 := Complex.norm_exp_ofReal_mul_I a

theorem ph_gap (a b : ℝ) : ph a * conj (ph b) = ph (a-b) := by
  unfold ph
  rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_sub]
  ring_nf

theorem ortho_swap (h : ⟪x,y⟫ = 0) : ⟪y,x⟫ = 0 := by
  rw [← inner_conj_symm, h, map_zero]

theorem half_factor : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1/2 := by
  rw [← mul_inv,← sq,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

/-- 01 and 07. The two occupied eigenmodes fix both the output and its dark port. -/
theorem arms {a b : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ho : ⟪x,y⟫ = 0)
    (hA : U x = ph a • x) (hB : U y = ph b • y) :
    U (plus x y) = plus (ph a • x) (ph b • y) ∧
    ‖plus x y‖ = 1 ∧ ‖plus x (-y)‖ = 1 ∧ ⟪plus x (-y),plus x y⟫ = 0 ∧
    ⟪plus x (-y),U (plus x y)⟫ = (ph a - ph b)/2 := by
  have step : U (plus x y) = plus (ph a • x) (ph b • y) := by
    simp only [plus,map_smul,map_add,hA,hB]
  refine ⟨step, (orthonormal_pair hx hy ho).1,
    (orthonormal_pair hx (show ‖-y‖ = 1 by rw [norm_neg,hy]) (by simp [ho])).1, ?_, ?_⟩
  · simp [plus,inner_add_left,inner_add_right,inner_neg_left,inner_smul_left,inner_smul_right,
      ho,ortho_swap ho,inner_self_eq_norm_sq_to_K,hx,hy]
  · rw [step]
    rw [plus,plus,inner_smul_left,inner_smul_right,map_inv₀,Complex.conj_ofReal,← mul_assoc,half_factor]
    simp only [inner_smul_right,inner_add_left,inner_add_right,inner_neg_left,ho,ortho_swap ho,inner_self_eq_norm_sq_to_K,
      hx,hy,RCLike.ofReal_one]
    ring

/-- 02. The probability uses the squared chord, not the chord. -/
theorem dark {a b : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ho : ⟪x,y⟫ = 0)
    (hA : U x = ph a • x) (hB : U y = ph b • y) :
    ‖⟪plus x (-y),U (plus x y)⟫‖^2 = ‖ph a - ph b‖^2/4 ∧
    ‖ph a - ph b‖^2/4 = Real.sin ((a-b)/2)^2 := by
  constructor
  · rw [(arms hx hy ho hA hB).2.2.2.2,norm_div,Complex.norm_ofNat]
    ring
  · have he : ‖ph a * conj (ph b)-1‖ = ‖ph a-ph b‖ := by
      rw [show ph a * conj (ph b)-1 = (ph a-ph b)*conj (ph b) by
        rw [sub_mul,Complex.mul_conj',ph_unit]; norm_num,
        norm_mul, RCLike.norm_conj, ph_unit, mul_one]
    have hc : ‖ph a * conj (ph b)-1‖/2 = |Real.sin ((a-b)/2)| := chord a b
    rw [he] at hc
    rw [show (4:ℝ) = 2^2 by norm_num,← div_pow,hc,sq_abs]

/-- 05. The integer in the energy lattice exists and may be negative. -/
theorem relative_grid (T e f : ℝ) (ht : 0<T) :
    wave T f / wave T e = 1 ↔ ∃ n : ℤ, (f-e)*T = 2*Real.pi*n := by
  have he : wave T e ≠ 0 := Complex.exp_ne_zero _
  rw [div_eq_one_iff_eq he, show wave T e = wave 1 (T*e) by simp [wave], wave_iff ht]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n,by linarith [(eq_div_iff ht.ne').mp (Complex.ofReal_injective hn)]⟩
  · rintro ⟨n,hn⟩
    exact ⟨n,congrArg Complex.ofReal ((eq_div_iff ht.ne').mpr (by linarith))⟩

/-- 06. Parseval for any finite occupied orthonormal family. -/
theorem finite_error {ι : Type*} [Fintype ι] (v : ι → H) (hv : Orthonormal ℂ v)
    (c : ι → ℂ) (E : ι → ℝ) (T θ : ℝ) (hU : ∀ j, U (v j) = wave T (E j) • v j) :
    ‖U (∑ j, c j • v j) - wave 1 θ • ∑ j, c j • v j‖^2 =
      ∑ j, ‖c j‖^2 * ‖wave T (E j) - wave 1 θ‖^2 := by
  let d j := c j * (wave T (E j) - wave 1 θ)
  have eq : U (∑ j, c j • v j) - wave 1 θ • ∑ j, c j • v j = ∑ j, d j • v j := by
    rw [map_sum, Finset.smul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,hU,smul_smul,smul_smul,← sub_smul]
    dsimp [d]
    ring_nf
  rw [eq]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, show ((↑‖∑ j, d j • v j‖ : ℂ)^2) = ⟪∑ j, d j • v j, ∑ j, d j • v j⟫ by rw [inner_self_eq_norm_sq_to_K]; rfl, sum_inner,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [inner_smul_left,hv.inner_right_fintype d,Complex.conj_mul']
    simp only [d,norm_mul,mul_pow,Complex.ofReal_mul,Complex.ofReal_pow]

/-- 08. The remainder is perpendicular to the input. -/
theorem channel (a z : H) (ha : ‖a‖ = 1) :
    z = ⟪a,z⟫ • a + (1 - rankOne a) z ∧ ⟪a,(1 - rankOne a) z⟫ = 0 := by
  change z = _ + (z - ⟪a,z⟫ • a) ∧ ⟪a,z - ⟪a,z⟫ • a⟫ = 0
  exact ⟨by abel, by simp [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,ha]⟩

/-- 12. Conjugation is in the first slot. -/
theorem rotating_entry (G : ℝ → H ≃ₗᵢ[ℂ] H) (V : H →L[ℂ] H) (t a b : ℝ)
    (hx : G t x = wave t a • x) (hy : G t y = wave t b • y) :
    ⟪y,General.rotating G V t x⟫ = ⟪G t y,V (G t x)⟫ ∧
    ⟪G t y,V (G t x)⟫ = ph (t*b) * ph (-(t*a)) * ⟪y,V x⟫ := by
  constructor
  · rw [← (G t).inner_map_map]
    change ⟪G t y,G t ((G t).symm (V (G t x)))⟫ = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  · rw [hy,hx,map_smul,inner_smul_left,inner_smul_right]
    simp only [wave, ph, ← Complex.exp_conj,map_mul,map_neg,Complex.conj_ofReal,
      Complex.conj_I,neg_mul_neg,Complex.ofReal_neg,mul_assoc]

/-- 14. Both off-diagonal elements and their signs are kept. -/
theorem readout (K : H →L[ℂ] H) (x y : H) :
    ⟪plus x (-y),K (plus x y)⟫ =
    (⟪x,K x⟫ - ⟪y,K y⟫ + ⟪x,K y⟫ - ⟪y,K x⟫)/2 := by
  rw [plus,plus,map_smul,inner_smul_left,inner_smul_right,map_inv₀,
    Complex.conj_ofReal,← mul_assoc,half_factor]
  simp only [map_add,inner_add_left,inner_add_right,inner_neg_left]
  ring

/-- 26. Exact operational comparison, on the full Hilbert space. -/
theorem three_readings [CompleteSpace H] {a b : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ho : ⟪x,y⟫ = 0)
    (hA : U x = ph a • x) (hB : U y = ph b • y) (hs : 0 < |Real.sin ((a-b)/2)|) :
    let s := |Real.sin ((a-b)/2)|
    ‖⟪plus x (-y),U (plus x y)⟫‖^2 = s^2 ∧
    Tolerance.residual U (rankOne (plus x y)) = s ∧
    sInf (admissibleCosts (plus x y) U 0) = 1/2 := by
  refine ⟨by rw [sq_abs,(dark hx hy ho hA hB).1,(dark hx hy ho hA hB).2],
    target_residual hx hy ho hA hB, ?_⟩
  have h := (exact_tolerance hx hy ho hA hB le_rfl).1
  simpa [hs] using h

end Detector.Reading

#print axioms Detector.Reading.ph_unit
#print axioms Detector.Reading.ph_gap
#print axioms Detector.Reading.ortho_swap
#print axioms Detector.Reading.half_factor
#print axioms Detector.Reading.arms
#print axioms Detector.Reading.dark
#print axioms Detector.Reading.relative_grid
#print axioms Detector.Reading.finite_error
#print axioms Detector.Reading.channel
#print axioms Detector.Reading.rotating_entry
#print axioms Detector.Reading.readout
#print axioms Detector.Reading.three_readings
