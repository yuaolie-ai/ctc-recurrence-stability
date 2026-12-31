import AffineAnalytic
import ReturnNull
import VarianceTest

open Detector Detector.General Detector.Generator MeasureTheory Filter Topology
open scoped ComplexInnerProductSpace ENNReal
noncomputable section
namespace Detector.Reading
set_option maxHeartbeats 1800000

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section Lines
variable [MeasurableSpace P] [BorelSpace P] [FiniteDimensional ℝ P]
open Detector.General.AnalyticEndpoint

/-- 09. At each fixed t the Jacobian follows from the scaling law of Haar measure. -/
theorem slice_volume (μ : Measure P) [μ.IsAddHaarMeasure] (E : Set P) (w : P)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (1/2)) :
    μ {p : P | p + t • (w-p) ∈ E} =
      ENNReal.ofReal |((1-t)^Module.finrank ℝ P)⁻¹| * μ E := by
  have hne : (1:ℝ) - t ≠ 0 := by linarith [ht.2]
  have heq : {p : P | p+t • (w-p) ∈ E} =
      (fun p : P => (1-t) • p) ⁻¹' ((fun y => t • w + y) ⁻¹' E) := by
    ext p
    simp only [Set.mem_setOf_eq,Set.mem_preimage,smul_sub,sub_smul,one_smul]
    rw [show p + (t • w - t • p) = t • w + (p - t • p) by abel]
  rw [heq,Measure.addHaar_preimage_smul μ hne,measure_preimage_add]

theorem tonelli_display (μ : Measure P) [μ.IsAddHaarMeasure] [SFinite μ] {E : Set P}
    (he : IsClosed E) (w : P)
    (h : ∀ p : P, ∀ s : ℝ, ∀ᶠ t in 𝓝[≠] s, p+t • (w-p) ∉ E) :
    let I := Set.Icc (0:ℝ) (1/2)
    let f := fun p : P => fun t : ℝ => E.indicator (fun _ => (1:ℝ≥0∞)) (p+t • (w-p))
    (∫⁻ p, ∫⁻ t in I, f p t ∂volume ∂μ) = 0 ∧
    (∫⁻ p, ∫⁻ t in I, f p t ∂volume ∂μ) =
       ∫⁻ t in I, ENNReal.ofReal |((1-t)^Module.finrank ℝ P)⁻¹| * μ E := by
  intro I f
  have hm : Measurable (Function.uncurry f) := by
    exact (measurable_const.indicator he.measurableSet).comp
      (show Continuous (fun z : P × ℝ => z.1 + z.2 • (w-z.1)) by fun_prop).measurable
  constructor
  · have hzero (p : P) : ∫⁻ t in I, f p t = 0 := by
      have ha : ∀ᵐ t : ℝ, p+t • (w-p) ∉ E := by
        rw [ae_iff]
        simp only [not_not]
        exact (countable_hits (E := {t | p+t • (w-p) ∈ E}) (h p)).measure_zero _
      rw [← lintegral_zero (μ := volume.restrict I)]
      exact lintegral_congr_ae ((ae_restrict_of_ae ha).mono fun t ht =>
        Set.indicator_of_not_mem ht _)
    simp only [hzero,lintegral_zero]
  · rw [lintegral_lintegral_swap hm.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := I) measurableSet_Icc] with t ht
    let S := {p : P | p+t • (w-p) ∈ E}
    have hmS : MeasurableSet S := he.measurableSet.preimage
      (show Continuous (fun p : P => p+t • (w-p)) by fun_prop).measurable
    have eh : (fun p => f p t) = S.indicator (fun _ => (1:ℝ≥0∞)) := by
      ext1 p
      by_cases hp : p + t • (w-p) ∈ E <;> simp [f,S,hp]
    rw [eh,lintegral_indicator hmS,setLIntegral_const,one_mul]
    exact slice_volume μ E w ht
end Lines

/-- 10. This derivative holds for all vectors, even outside the graph domain. -/
theorem interaction_derivative
    {K : H → H → Prop} {G : P → ℝ → H ≃ₗᵢ[ℂ] H} {J : P →L[ℝ] (H →L[ℂ] H)}
    (hd : Dense {x | ∃ y, K x y})
    (hG : ∀ p, Autonomous (fun x y => K x (y - J p x)) (G p))
    (p v : P) (s t : ℝ) (x : H) :
    HasDerivAt (fun r => (G p r).symm (G (p+s • v) r x))
      ((-Complex.I * (s:ℂ)) • rotating (G p) (J v) t
        ((G p t).symm (G (p+s • v) t x))) t := by
  have h := General.Affine.deriv hd hG p (p+s • v) x t
  rw [add_sub_cancel_left,map_smul] at h
  simpa only [rotating_apply,ContinuousLinearMap.smul_apply,← Complex.coe_smul,map_smul,
    mul_smul] using h

theorem cancel_terms (V : H → H) (A : H ≃ₗᵢ[ℂ] H) (u d : H) (s : ℝ) :
    Complex.I • A d - Complex.I • A (d + s • V u) =
      (-Complex.I * (s:ℂ)) • A (V u) := by
  rw [← Complex.coe_smul,map_add,map_smul,smul_add,neg_mul,neg_smul,mul_smul]
  abel

/-- 11. The earlier interaction is on the right. Strong continuity suffices. -/
theorem first_two [CompleteSpace H] (B : ℝ → H →L[ℂ] H)
    (hc : ∀ x, Continuous (fun r => B r x)) (x : H) (t : ℝ) :
    let A := fun r => -Complex.I • B r
    dysonCoeff A 0 1 x t = -Complex.I • (∫ r in (0:ℝ)..t, B r x) ∧
    dysonCoeff A 0 2 x t = (-Complex.I)^2 •
      (∫ r in (0:ℝ)..t, ∫ q in (0:ℝ)..r, B r (B q x)) := by
  intro A
  have d (u : ℝ) : dysonCoeff A 0 1 x u = -Complex.I • (∫ q in (0:ℝ)..u, B q x) := by
    simp only [A,dysonCoeff,ContinuousLinearMap.smul_apply,intervalIntegral.integral_smul]
  refine ⟨d t,?_⟩
  rw [dysonCoeff, sq, mul_smul,← intervalIntegral.integral_smul,
    ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [d]
  simp only [A,ContinuousLinearMap.smul_apply,map_smul,
    (B r).intervalIntegral_comp_comm ((hc x).intervalIntegrable 0 r)]

/-- 13. Separate the zero-frequency branch before evaluating the quotient. -/
theorem resonance (T Δ : ℝ) (hl : ∃ k : ℤ, Δ*T=2*Real.pi*k) :
    let c := Complex.I*(Δ:ℂ)
    let q := ∫ t in (0:ℝ)..T, Complex.exp (c * t)
    (Δ ≠ 0 → q = (Complex.exp (c*T)-1)/c ∧ (Complex.exp (c*T)-1)/c = 0) ∧
    (Δ = 0 → q = (T:ℂ)) := by
  intro c q
  constructor
  · intro h
    have hn : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr h)
    obtain ⟨k,hk⟩ := hl
    have he : c*T = (k:ℂ)*(2*Real.pi*Complex.I) := by
      unfold c
      rw [mul_assoc,← Complex.ofReal_mul,hk]
      push_cast
      ring
    constructor
    · simp [q,integral_exp_mul_complex hn]
    · rw [he,Complex.exp_int_mul_two_pi_mul_I,sub_self,zero_div]
  · intro h
    simp [q,c,h,intervalIntegral.integral_const,Complex.real_smul]

/-- 15. Each unordered pair is counted once. -/
theorem variance {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] (E : ι → ℝ) :
    let d : ℝ := Fintype.card ι
    let m := (∑ i, E i) / d
    (∑ i, ∑ j, if i < j then (E i-E j)^2 else 0) =
      d*(∑ i, E i^2) - (∑ i, E i)^2 ∧
    d*(∑ i, E i^2) - (∑ i, E i)^2 = d * ∑ i, (E i - m)^2 := by
  intro d m
  have hd : d ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  constructor
  · let a (i j : ι) := if i < j then (E i - E j)^2 else 0
    have h : (∑ i, ∑ j, (E i - E j)^2) = (∑ i, ∑ j, a i j) + ∑ i, ∑ j, a j i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rcases lt_trichotomy i j with h|h|h
      · simp [a,h,not_lt_of_ge h.le]
      · simp [a,h]
      · simp [a,h,not_lt_of_ge h.le,sub_sq_comm (E j) (E i)]
    rw [General.Variance.pair_sum,Finset.sum_comm (f := fun i j => a j i)] at h
    unfold General.Variance.spread at h
    change (∑ i, ∑ j, a i j) = _
    dsimp only [d]
    linarith
  · simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,← Finset.sum_mul]
    change _ = d * ((_ - _) + d * m^2)
    dsimp only [m]
    field_simp
    ring
end Detector.Reading

#print axioms Detector.Reading.slice_volume
#print axioms Detector.Reading.tonelli_display
#print axioms Detector.Reading.interaction_derivative
#print axioms Detector.Reading.cancel_terms
#print axioms Detector.Reading.first_two
#print axioms Detector.Reading.resonance
#print axioms Detector.Reading.variance
