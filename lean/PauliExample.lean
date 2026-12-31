import SpinPaths
import CommutatorPriceFinite
import Mathlib.Tactic.FinCases

/-! Two qubits in the ordered computational basis 00,01,10,11.
ZI and XX are written by their action on the four coordinates. -/
open scoped ComplexInnerProductSpace ComplexConjugate
open Detector.Generator Detector.Clifford Detector.Tolerance Detector.Return
noncomputable section
namespace Detector.Pauli
set_option maxHeartbeats 1300000

abbrev Two := EuclideanSpace ℂ (Fin 4)

def zLinear : Two →ₗ[ℂ] Two where
  toFun v := ![v 0, v 1, -(v 2), -(v 3)]
  map_add' v w := by
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [PiLp.add_apply,add_comm]
  map_smul' c v := by
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [PiLp.smul_apply]

def xLinear : Two →ₗ[ℂ] Two where
  toFun v := ![v 3, v 2, v 1, v 0]
  map_add' v w := by
    apply PiLp.ext
    intro j
    fin_cases j <;> rfl
  map_smul' c v := by
    apply PiLp.ext
    intro j
    fin_cases j <;> rfl

def ZI : Two →L[ℂ] Two := zLinear.toContinuousLinearMap
def XX : Two →L[ℂ] Two := xLinear.toContinuousLinearMap

theorem z_apply (v : Two) (j : Fin 4) :
    ZI v j = ![v 0, v 1, -(v 2), -(v 3)] j := rfl
theorem x_apply (v : Two) (j : Fin 4) :
    XX v j = ![v 3, v 2, v 1, v 0] j := rfl

theorem pauli_pair : Pair ZI XX := by
  constructor
  · intro v
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [z_apply]
  · intro v
    apply PiLp.ext
    intro j
    fin_cases j <;> rfl
  · intro v
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [x_apply,z_apply]
  · intro v w
    simp [PiLp.inner_apply,Fin.sum_univ_succ,z_apply]
  · intro v w
    simp [PiLp.inner_apply,Fin.sum_univ_succ,x_apply]
    abel

/-- (|00⟩ + i |10⟩)/√2, independent of both external parameters. -/
def raw : Two := ![1, 0, Complex.I, 0]
def input : Two := (Real.sqrt 2 : ℂ)⁻¹ • raw

theorem raw_apply (j : Fin 4) : raw j = ![1, 0, Complex.I, 0] j := rfl

theorem input_data : ‖input‖ = 1 ∧ ⟪input,ZI input⟫ = 0 ∧ ⟪input,XX input⟫ = 0 := by
  have hn : ‖raw‖^2 = 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    simp [PiLp.inner_apply,Fin.sum_univ_succ,raw_apply,RCLike.inner_apply]
    norm_num
  have hz : ⟪raw,ZI raw⟫ = 0 := by
    simp [PiLp.inner_apply,Fin.sum_univ_succ,z_apply,raw_apply,RCLike.inner_apply]
  have hq : ⟪raw,XX raw⟫ = 0 := by
    simp [PiLp.inner_apply,Fin.sum_univ_succ,x_apply,raw_apply,RCLike.inner_apply]
  have ht : ‖raw‖ = Real.sqrt 2 := by rw [← hn,Real.sqrt_sq (norm_nonneg _)]
  refine ⟨?_,?_,?_⟩
  · rw [input,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (Real.sqrt_nonneg _),ht,inv_mul_cancel₀ (by positivity)]
  · simp [input,map_smul,inner_smul_left,inner_smul_right,hz]
  · simp [input,map_smul,inner_smul_left,inner_smul_right,hq]

variable {K : Two → Two → Prop} {U : ℝ → Two ≃ₗᵢ[ℂ] Two} {T a b u : ℝ}

theorem balanced_input (hu : Autonomous K U) (ht : 0 < T)
    (hk : ∀ v, K v ((Real.pi / T) • (mixOp ZI XX a b v))) (hr : 0 < a^2+b^2) :
    let s := |Real.sin (Real.pi*Real.sqrt (a^2+b^2))|
    residual (U T) (rankOne input) = s ∧
    ∀ ε : ℝ, 0 ≤ ε → IsLeast (admissibleCosts input (U T) ε) (price s ε) :=
  balanced pauli_pair (Real.sq_sqrt hr.le) (Real.sqrt_pos.mpr hr) input_data.1
    input_data.2.1 input_data.2.2 hu ht hk

theorem linear_path (hu : Autonomous K U) (ht : 0 < T)
    (hk : ∀ v, K v ((Real.pi / T) • (mixOp ZI XX 1 u v))) (hn : u ≠ 0)
    (hs : |u| < Real.sqrt 3) :
    0 < residual (U T) (rankOne input) ∧
    IsLeast (admissibleCosts input (U T) 0) (1/2) ∧
    ∀ ε : ℝ, 0 ≤ ε → IsLeast (admissibleCosts input (U T) ε)
      (price |Real.sin (Real.pi*Real.sqrt (1+u^2))| ε) := by
  have h := balanced_input hu ht hk (by positivity)
  simp only [one_pow] at h
  have hp := linear_split hn hs
  exact ⟨hp.trans_eq h.1.symm,by simpa [price,hp] using h.2 0 le_rfl,h.2⟩

theorem rotating_path (hu : Autonomous K U) (ht : 0 < T)
    (hk : ∀ v, K v ((Real.pi / T) • (mixOp ZI XX (Real.cos u) (Real.sin u) v))) :
    ∀ v, U T v = -v := rotation pauli_pair u hu ht hk

theorem endpoint (hu : Autonomous K U) (ht : 0 < T)
    (hk : ∀ v, K v ((Real.pi / T) • (mixOp ZI XX a b v))) {r : ℝ}
    (hr : r^2 = a^2+b^2) (hp : 0 < r) (v : Two) :
    U T v = (Real.cos (Real.pi*r) : ℂ) • v -
      ((Real.sin (Real.pi*r) : ℂ)*Complex.I) • ((r:ℂ)⁻¹ • mixOp ZI XX a b v) := by
  let Q := mixOp ZI XX a b
  let w := (r:ℂ)⁻¹ • Q v
  have hn : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hs : Q w = (r:ℂ) • v := by
    rw [show w = (r:ℂ)⁻¹ • Q v from rfl,map_smul]
    unfold Q
    rw [square pauli_pair hr,sq,mul_smul,inv_smul_smul₀ hn]
  have h₁ : Q (v + w) = (r:ℂ) • (v + w) := by
    rw [map_add,hs,smul_add,show (r:ℂ) • w = Q v from smul_inv_smul₀ hn _,add_comm]
  have h₂ : Q (v - w) = ((-r:ℝ):ℂ) • (v - w) := by
    rw [map_sub,hs,Complex.ofReal_neg,neg_smul,smul_sub,
      show (r:ℂ) • w = Q v from smul_inv_smul₀ hn _,neg_sub]
  have he := eigen_step hu ht hk h₁
  have hf := eigen_step hu ht hk h₂
  rw [map_add,Complex.ofReal_neg,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,
    ← Complex.ofReal_cos,← Complex.ofReal_sin] at he
  rw [map_sub,mul_neg,neg_neg,Complex.exp_mul_I,← Complex.ofReal_cos,
    ← Complex.ofReal_sin] at hf
  apply smul_right_injective Two (by norm_num : (2:ℂ) ≠ 0)
  change (2:ℂ) • U T v = (2:ℂ) • _
  calc
    _ = (U T v + U T w) + (U T v - U T w) := by rw [two_smul]; abel
    _ = _ := by rw [he,hf]; unfold w Q; module

/-- All-state recurrence precisely at the integer radii, origin included. -/
theorem classification (hu : Autonomous K U) (ht : 0 < T)
    (hk : ∀ v, K v ((Real.pi / T) • (mixOp ZI XX a b v))) :
    (∃ z : ℂ, ∀ v, U T v = z • v) ↔ ∃ n : ℕ, Real.sqrt (a^2 + b^2) = n := by
  rcases (show 0 ≤ a^2+b^2 by positivity).eq_or_lt with h|h
  · have ha : a = 0 := by nlinarith [sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a]
    subst a b
    constructor
    · intro _
      exact ⟨0,by simp⟩
    · intro _
      refine ⟨1,fun v => ?_⟩
      have hv : mixOp ZI XX 0 0 v = ((0:ℝ):ℂ) • v := by simp [mixOp]
      simpa using eigen_step hu ht hk hv
  let r := Real.sqrt (a^2 + b^2)
  have hr : 0 < r := Real.sqrt_pos.mpr h
  constructor
  · rintro ⟨z,hz⟩
    have h0 : residual (U T) (rankOne input) ≤ 0 :=
      (zero_residual_iff (Marginal.normal_pure input_data.1)).mpr
        (fun v => by rw [hz,hz,map_smul])
    rw [(balanced_input hu ht hk h).1] at h0
    have hs : Real.sin (Real.pi*r) = 0 := abs_nonpos_iff.mp h0
    obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp hs
    have he : r = (n:ℝ) := by
      apply mul_left_cancel₀ Real.pi_ne_zero
      linarith
    have hn' : 0 ≤ n := by exact_mod_cast (show (0:ℝ) ≤ (n:ℝ) by rw [← he]; exact hr.le)
    exact ⟨n.toNat,he.trans (by exact_mod_cast (Int.toNat_of_nonneg hn').symm)⟩
  · rintro ⟨n,hn⟩
    have hs : Real.sin (Real.pi*r) = 0 := by
      apply Real.sin_eq_zero_iff.mpr
      refine ⟨n,?_⟩
      change r = (n:ℝ) at hn
      rw [hn]
      push_cast
      ring
    refine ⟨(Real.cos (Real.pi*r) : ℂ),?_⟩
    intro v
    rw [endpoint hu ht hk (Real.sq_sqrt h.le) hr v,hs]
    simp [r]

#print axioms classification
#print axioms endpoint
#print axioms pauli_pair
#print axioms input_data
#print axioms balanced_input
#print axioms linear_path
#print axioms rotating_path
end Detector.Pauli
