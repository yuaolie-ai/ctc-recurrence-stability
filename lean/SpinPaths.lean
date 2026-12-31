import CliffordPair

/-! Exact single orbit, attained cost and two paths. The generator is
(pi/T) times the real linear combination of the two involutions. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
namespace Detector.Clifford
open Detector.Generator Detector.Resonant Detector.Tolerance Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {K : H → H → Prop} {U : ℝ → H ≃ₗᵢ[ℂ] H}
  {A B : H →L[ℂ] H} {x : H} {a b r T : ℝ}

theorem eigen_step (hu : Autonomous K U) (ht : 0 < T)
    (hk : ∀ y, K y ((Real.pi / T) • (mixOp A B a b y)))
    (hx : mixOp A B a b x = (r:ℂ) • x) :
    U T x = Complex.exp (((-(Real.pi*r):ℝ):ℂ)*Complex.I) • x := by
  have hh := hk x
  rw [hx,Complex.coe_smul,smul_smul] at hh
  have he := eigen_time hu hh T
  rw [show T * (Real.pi / T * r) = Real.pi * r by field_simp] at he
  exact he

theorem balanced [CompleteSpace H] (h : Pair A B) (hr : r^2 = a^2+b^2) (hp : 0 < r)
    (hx : ‖x‖ = 1) (ha : ⟪x,A x⟫ = 0) (hb : ⟪x,B x⟫ = 0)
    (hu : Autonomous K U) (ht : 0 < T)
    (hk : ∀ y, K y ((Real.pi / T) • (mixOp A B a b y))) :
    residual (U T) (rankOne x) = |Real.sin (Real.pi*r)| ∧
    ∀ ε : ℝ, 0 ≤ ε → IsLeast (admissibleCosts x (U T) ε) (price |Real.sin (Real.pi*r)| ε) := by
  obtain ⟨u,v,h₁,h₂,ho,he,hu',hv'⟩ := sectors h hr hp hx ha hb
  have hA := eigen_step hu ht hk hu'
  rw [← Complex.ofReal_neg] at hv'
  have hB := eigen_step hu ht hk hv'
  have hsin : |Real.sin ((-(Real.pi*r) - -(Real.pi * -r))/2)| = |Real.sin (Real.pi*r)| := by
    rw [show (-(Real.pi*r) - -(Real.pi * -r))/2 = -(Real.pi*r) by ring,Real.sin_neg,abs_neg]
  rw [he]
  refine ⟨(target_residual h₁ h₂ ho hA hB).trans hsin,fun ε hε => ?_⟩
  have ht' := sharp_price h₁ h₂ ho hA hB hε
  rw [chord,hsin] at ht'
  exact ht'

theorem rotation (h : Pair A B) (u : ℝ) (hu : Autonomous K U) (ht : 0 < T)
    (hk : ∀ y, K y ((Real.pi / T) • (mixOp A B (Real.cos u) (Real.sin u) y))) (y : H) :
    U T y = -y := by
  let Q := mixOp A B (Real.cos u) (Real.sin u)
  have hr : (1:ℝ)^2 = Real.cos u ^ 2 + Real.sin u ^ 2 :=
    by rw [one_pow,add_comm,Real.sin_sq_add_cos_sq]
  have h2 : Q (Q y) = y := by simpa only [Complex.ofReal_one,one_pow,one_smul] using square h hr y
  have h₁ : Q (y + Q y) = ((1:ℝ):ℂ) • (y + Q y) := by
    rw [map_add,h2,add_comm,Complex.ofReal_one,one_smul]
  have h₂ : Q (y - Q y) = ((-1:ℝ):ℂ) • (y - Q y) := by
    rw [map_sub,h2,Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul,neg_sub]
  have hp := eigen_step hu ht hk h₁
  have hm := eigen_step hu ht hk h₂
  simp only [mul_one,mul_neg,neg_neg,Complex.ofReal_neg,neg_mul,Complex.exp_neg,
    Complex.exp_pi_mul_I,inv_neg,inv_one,neg_one_smul,map_add,map_sub] at hp hm
  have hh : (2:ℂ) • U T y = (2:ℂ) • (-y) := by
    rw [two_smul,two_smul]
    calc
      _ = (U T y + U T (Q y)) + (U T y - U T (Q y)) := by abel
      _ = _ := by rw [hp,hm]; abel
  exact smul_right_injective H (by norm_num : (2:ℂ) ≠ 0) hh


theorem linear_split {u : ℝ} (hu : u ≠ 0) (hu' : |u| < Real.sqrt 3) :
    0 < |Real.sin (Real.pi * Real.sqrt (1+u^2))| := by
  let r := Real.sqrt (1+u^2)
  have h1 : 1 < r := by
    have := Real.sq_sqrt (show 0 ≤ 1+u^2 by positivity)
    unfold r
    nlinarith [sq_pos_of_ne_zero hu,Real.sqrt_nonneg (1+u^2)]
  have h2 : r < 2 := by
    have hh := (Real.lt_sqrt (abs_nonneg u)).mp hu'
    rw [sq_abs] at hh
    unfold r
    nlinarith [Real.sq_sqrt (show 0 ≤ 1+u^2 by positivity)]
  have hp := Real.pi_pos
  have hn := Real.sin_pos_of_pos_of_lt_pi
    (show 0 < Real.pi * r - Real.pi by nlinarith)
    (show Real.pi * r - Real.pi < Real.pi by nlinarith)
  rw [Real.sin_sub_pi] at hn
  exact abs_pos.mpr (by change Real.sin (Real.pi * r) ≠ 0; linarith)

#print axioms eigen_step
#print axioms balanced
#print axioms rotation
#print axioms linear_split
end Detector.Clifford
