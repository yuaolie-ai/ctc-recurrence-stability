import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import AnalyticDichotomy
import BlockPreparation
import LatticeNecBase

/-! The smooth nonanalytic control law in the first paper, Section 3.
Near zero the factorization into two ordinary flat functions avoids
any assumption about the smoothness of the positive-part map. -/
open Filter Topology
open scoped ContDiff ComplexInnerProductSpace
noncomputable section
namespace Detector.SmoothExample
open Detector.Spectral Detector.FieldCuts Detector.Autonomy
open Detector.Marginal Detector.General.AnalyticEndpoint
set_option maxHeartbeats 1400000

def h (u : ℝ) : ℝ := if u ≤ 0 then 0 else Real.exp (-1/u^2)

theorem h_factor {u : ℝ} (hu : u < 1) :
    h u = expNegInvGlue u * expNegInvGlue (u^2/(1-u)) := by
  by_cases hz : u ≤ 0
  · rw [h,if_pos hz,expNegInvGlue.zero_of_nonpos hz,zero_mul]
  have hp : 0 < u := lt_of_not_ge hz
  have hq : 0 < 1-u := sub_pos.mpr hu
  have ht : 0 < u^2/(1-u) := by positivity
  rw [h,if_neg hz,expNegInvGlue,if_neg hz,expNegInvGlue,if_neg ht.not_le,← Real.exp_add]
  congr 1
  field_simp
  ring

theorem h_smooth : ContDiff ℝ ∞ h := by
  rw [contDiff_iff_contDiffAt]
  intro u
  have hglue : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  by_cases hu : u < 1
  · have hc : ContDiffAt ℝ ∞ (fun t : ℝ => t^2/(1-t)) u :=
      (contDiffAt_id.pow 2).div (contDiffAt_const.sub contDiffAt_id) (sub_pos.mpr hu).ne'
    refine (hglue.contDiffAt.mul (hglue.contDiffAt.comp u hc)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hu] with x hx
    exact h_factor hx
  · have hp : 0 < u := by linarith
    have hc : ContDiffAt ℝ ∞ (fun t : ℝ => t^2) u := contDiffAt_id.pow 2
    refine (hglue.contDiffAt.comp u hc).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hp] with t ht
    simp only [Function.comp_apply,h,if_neg ht.not_le,expNegInvGlue,
      if_neg (pow_pos ht 2).not_le,neg_div,one_div]

theorem h_zero (u : ℝ) : h u = 0 ↔ u ≤ 0 := by
  unfold h
  split
  · simp_all
  · simp_all [Real.exp_ne_zero]

theorem h_range {u : ℝ} (hu : 0 < u) : 0 < h u ∧ h u < 1 := by
  rw [h,if_neg hu.not_le]
  exact ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by norm_num) (pow_pos hu 2))⟩

theorem phases_equal (u : ℝ) :
    wave 1 (h u) = wave 1 (-h u) ↔ u ≤ 0 := by
  by_cases hu : u ≤ 0
  · rw [(h_zero u).mpr hu,neg_zero]
    simp [hu]
  have hr := h_range (lt_of_not_ge hu)
  rw [wave,wave,one_mul,one_mul,Complex.ofReal_neg,neg_neg]
  have he := Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (x := -((h u):ℂ) * Complex.I) (y := ((h u):ℂ) * Complex.I)
  have h₁ : (-((h u):ℂ) * Complex.I).im = -h u := by simp
  have h₂ : (((h u):ℂ) * Complex.I).im = h u := by simp
  refine ⟨fun hph => ?_,fun h => (hu h).elim⟩
  have eq := congrArg Complex.im (he (by rw [h₁];linarith [Real.two_le_pi]) (by rw [h₁];linarith [Real.two_le_pi])
    (by rw [h₂];linarith [Real.two_le_pi]) (by rw [h₂];linarith [Real.two_le_pi]) hph)
  rw [h₁,h₂] at eq
  linarith

theorem not_analytic_half {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ∀ u, f u = 0 ↔ u ≤ 0) : ¬ AnalyticAt ℝ f 0 := by
  intro ha
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with hp|hn
  · have he : ∀ᶠ u in 𝓝[>] (0:ℝ), f u = 0 := hp.filter_mono nhdsWithin_le_nhds
    obtain ⟨x,hx,hz⟩ := (he.and self_mem_nhdsWithin).exists
    exact not_lt_of_ge ((hf x).mp hx) hz
  · have he := hn.filter_mono (nhdsLT_le_nhdsNE (0:ℝ))
    obtain ⟨x,hx,hz⟩ := (he.and self_mem_nhdsWithin).exists
    exact hx ((hf x).mpr (le_of_lt hz))

theorem h_not_analytic : ¬ AnalyticAt ℝ h 0 := not_analytic_half h_zero

#print axioms h_factor
#print axioms h_smooth
#print axioms h_zero
#print axioms h_range
#print axioms phases_equal
#print axioms h_not_analytic

/-- Multiplication by one energy phase on the scalar Hilbert space. -/
def phaseGate (E : ℝ) : ℂ ≃ₗᵢ[ℂ] ℂ where
  toFun z := wave 1 E * z
  invFun z := (wave 1 E)⁻¹ * z
  left_inv z := inv_mul_cancel_left₀ (Complex.exp_ne_zero _) z
  right_inv z := mul_inv_cancel_left₀ (Complex.exp_ne_zero _) z
  map_add' z w := mul_add _ z w
  map_smul' c z := by simp [mul_left_comm]
  norm_map' z := by
    change ‖wave 1 E * z‖ = ‖z‖
    rw [norm_mul,wave_unit,one_mul]

/-- The two entries of exp(-i h(u) Z), in the eigenbasis of Pauli Z. -/
def gate (u : ℝ) : Joint ℂ ≃ₗᵢ[ℂ] Joint ℂ :=
  controlled (phaseGate (h u)) (phaseGate (-h u))

theorem gate_apply (u : ℝ) (x : Joint ℂ) :
    gate u x = pair (wave 1 (h u) * x false) (wave 1 (-h u) * x true) := rfl

theorem all_returns (u : ℝ) : AllReturns gate u ↔ u ≤ 0 := by
  constructor
  · rintro ⟨z,hz⟩
    have hh := hz (pair 1 1)
    rw [gate_apply,pair_scale,fst,snd,smul_eq_mul,mul_one,mul_one,mul_one] at hh
    obtain ⟨he,hf⟩ := pair_equal.mp hh
    exact (phases_equal u).mp (he.trans hf.symm)
  · intro hu
    refine ⟨wave 1 (h u),fun x => ?_⟩
    rw [gate_apply,← (phases_equal u).mpr hu]
    conv_rhs => rw [← pair_split x,pair_scale]
    rfl

theorem wave_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun u => wave 1 (f u)) := by
  simp only [wave,one_mul]
  have hc : ContDiff ℝ ∞ (fun u => (f u:ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  exact (hc.neg.mul contDiff_const).cexp

theorem gate_decompose (u : ℝ) :
    (gate u : Joint ℂ →L[ℂ] Joint ℂ) =
      wave 1 (h u) • diagJoint 1 0 + wave 1 (-h u) • diagJoint 0 1 := by
  apply ContinuousLinearMap.ext
  intro x
  change gate u x = wave 1 (h u) • pair (x false) 0 + wave 1 (-h u) • pair 0 (x true)
  rw [gate_apply]
  apply PiLp.ext
  intro i
  cases i <;> simp [smul_eq_mul]

theorem gate_smooth : ContDiff ℝ ∞ (fun u => (gate u : Joint ℂ →L[ℂ] Joint ℂ)) := by
  simp_rw [gate_decompose]
  have aux (A : Joint ℂ →L[ℂ] Joint ℂ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ (fun u => f u • A) :=
    (((ContinuousLinearMap.id ℂ ℂ).smulRight A).restrictScalars ℝ).contDiff.comp hf
  exact (aux (diagJoint 1 0) (wave_smooth h_smooth)).add
    (aux (diagJoint 0 1) (wave_smooth h_smooth.neg))

theorem gate_not_analytic :
    ¬ AnalyticAt ℝ (fun u => (gate u : Joint ℂ →L[ℂ] Joint ℂ)) 0 := by
  intro ha
  have hz (u : ℝ) :
      (gate u : Joint ℂ →L[ℂ] Joint ℂ) - 1 = 0 ↔ u ≤ 0 := by
    rw [sub_eq_zero]
    constructor
    · intro he
      apply (all_returns u).mp
      exact ⟨1,fun x => (DFunLike.congr_fun he x).trans (one_smul ℂ x).symm⟩
    · intro hu
      apply ContinuousLinearMap.ext
      intro x
      change gate u x = x
      rw [gate_apply,(h_zero u).mpr hu]
      simp [wave,pair_split]
  exact not_analytic_half hz (ha.sub analyticAt_const)

#print axioms gate_apply
#print axioms all_returns
#print axioms wave_smooth
#print axioms gate_decompose
#print axioms gate_smooth
#print axioms gate_not_analytic
end Detector.SmoothExample
