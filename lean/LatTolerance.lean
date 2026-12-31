import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Exact resolution threshold on the first monotone interval of the two-qubit
example, including an explicit relative error estimate at small tolerance. -/
open Real Filter Topology Asymptotics
noncomputable section
namespace Detector.Pauli
set_option maxHeartbeats 1200000

def resolution (ε : ℝ) : ℝ := √((1 + π⁻¹ * arcsin ε)^2 - 1)

theorem resolution_iff {u ε : ℝ} (hu : √(1+u^2) ≤ 3/2) (hε : 0 ≤ ε) (h1 : ε ≤ 1) :
    |sin (π * √(1+u^2))| ≤ ε ↔ |u| ≤ resolution ε := by
  let r := √(1+u^2)
  have hr : r^2 = 1+u^2 := sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := sqrt_nonneg _
  have hr1 : 1 ≤ r := by nlinarith [sq_nonneg u]
  change r ≤ 3/2 at hu
  have ha : 0 ≤ π*r - π := by nlinarith [pi_pos]
  have hb : π*r - π ≤ π/2 := by nlinarith [pi_pos]
  have hc : 0 ≤ sin (π*r-π) := sin_nonneg_of_nonneg_of_le_pi ha (by linarith [pi_pos])
  have hd : |sin (π*r)| = sin (π*r-π) := by
    rw [← abs_of_nonneg hc, sin_sub_pi, abs_neg]
  have he : 0 ≤ arcsin ε := arcsin_nonneg.mpr hε
  have hf : sin (π*r-π) ≤ ε ↔ π*r-π ≤ arcsin ε := by
    have h := strictMonoOn_sin.le_iff_le (a := π*r-π) (b := arcsin ε)
      ⟨by linarith [pi_pos], hb⟩ ⟨by linarith [pi_pos],arcsin_le_pi_div_two _⟩
    rw [sin_arcsin (by linarith) h1] at h
    exact h
  have hg : π*r-π ≤ arcsin ε ↔ r ≤ 1 + π⁻¹ * arcsin ε := by
    rw [← sub_le_iff_le_add', inv_mul_eq_div, le_div_iff₀ pi_pos]
    ring_nf
  let b := 1 + π⁻¹ * arcsin ε
  have hb1 : 1 ≤ b := by dsimp [b]; exact le_add_of_nonneg_right (by positivity)
  have hh : 0 ≤ b^2-1 := by nlinarith
  change |sin (π*r)| ≤ ε ↔ |u| ≤ √(b^2-1)
  rw [hd,hf,hg,le_sqrt (abs_nonneg _) hh,sq_abs]
  change r ≤ b ↔ u^2 ≤ b^2-1
  constructor
  · intro h
    nlinarith [pow_le_pow_left₀ hr0 h 2]
  · intro h
    nlinarith

private theorem sin_approx {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ x - sin x ∧ x - sin x ≤ x^2/4 := by
  have hh := sin_bound (show |x| ≤ 1 by rwa [abs_of_nonneg hx])
  rw [abs_of_nonneg hx] at hh
  have h4 : x^4 ≤ x^3 := by nlinarith [mul_le_mul_of_nonneg_left hx1 (pow_nonneg hx 3)]
  have h3 : x^3 ≤ x^2 := by nlinarith [mul_le_mul_of_nonneg_left hx1 (sq_nonneg x)]
  have h0 := pow_nonneg hx 3
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  constructor <;> linarith

theorem resolution_error {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) (ha : arcsin ε ≤ 1) :
    0 ≤ resolution ε / √(2*ε/π) - 1 ∧
      resolution ε / √(2*ε/π) - 1 ≤ (1 + 2 * π⁻¹) * ε := by
  have h0 := arcsin_nonneg.mpr he.le
  have h := sin_approx h0 ha
  rw [sin_arcsin (by linarith) he1] at h
  let x := arcsin ε
  have hx : x ≤ 2*ε := by
    change x ≤ 1 at ha
    change 0 ≤ x - ε ∧ x - ε ≤ x^2/4 at h
    change 0 ≤ x at h0
    nlinarith
  have hx2 : x^2 ≤ (2*ε)^2 := pow_le_pow_left₀ h0 hx 2
  have hx3 : x - ε ≤ ε^2 := by
    change 0 ≤ x - ε ∧ x - ε ≤ x^2/4 at h
    linarith
  let k := π⁻¹
  have hk : 0 < k := inv_pos.mpr pi_pos
  let a := (1 + k*x)^2 - 1
  let b := 2*ε*k
  have hb : 0 < b := by unfold b; positivity
  have hax : a-b = 2*k*(x-ε) + k^2*x^2 := by unfold a b; ring
  have hxa : 0 ≤ x-ε := h.1
  have hab : 0 ≤ a-b := by rw [hax]; positivity
  have hap : 0 ≤ a := by linarith
  have hq : a-b ≤ ((1+2*k)*ε) * b := by
    rw [hax]
    refine (add_le_add (mul_le_mul_of_nonneg_left hx3 (by positivity : 0 ≤ 2*k))
      (mul_le_mul_of_nonneg_left hx2 (sq_nonneg k))).trans_eq ?_
    unfold b
    ring
  let R := √a / √b
  have hr1 : 1 ≤ R := (one_le_div (sqrt_pos.2 hb)).mpr (sqrt_le_sqrt (by linarith))
  have hr2 : R^2 ≤ (1+2*k)*ε + 1 := by
    unfold R
    rw [div_pow,sq_sqrt hap,sq_sqrt hb.le,div_le_iff₀ hb]
    linarith
  rw [div_eq_mul_inv (2*ε) π]
  change 0 ≤ R - 1 ∧ R - 1 ≤ (1+2*k)*ε
  constructor <;> nlinarith

theorem resolution_asymptotic :
    (fun ε : ℝ => resolution ε / √(2*ε/π) - 1) =O[𝓝[>] (0:ℝ)] (fun ε => ε) := by
  refine IsBigO.of_bound (1 + 2 * π⁻¹) ?_
  have h : Tendsto arcsin (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (continuous_arcsin.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with ε he he1 ha
  have hp : 0 < ε := he
  have hm : ε < 1 := he1
  have hn : arcsin ε < 1 := ha
  obtain ⟨hnn,hb⟩ := resolution_error hp hm.le hn.le
  simpa only [Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_pos hp] using hb

#print axioms resolution_iff
#print axioms resolution_error
#print axioms resolution_asymptotic
end Detector.Pauli

