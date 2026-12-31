import ResonantBlock
import GenericDirections

/-! The unperturbed group may already include a longitudinal interaction.
We only use strong continuity. Perturbations use the operator norm. -/
open Filter Topology MeasureTheory
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Instability
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Real space of bounded self-adjoint spin-flipping operators. -/
def transverse (S : H →L[ℂ] H) : Submodule ℝ (H →L[ℂ] H) where
  carrier := {V | (∀ x y, ⟪x,V y⟫ = ⟪V x,y⟫) ∧ ∀ x, S (V x) = -(V (S x))}
  zero_mem' := by simp
  add_mem' := by
    intro V W hV hW
    constructor
    · intro x y
      simp only [ContinuousLinearMap.add_apply,inner_add_right,inner_add_left,hV.1,hW.1]
    · intro x
      simp only [ContinuousLinearMap.add_apply,map_add,hV.2,hW.2,neg_add]
  smul_mem' := by
    intro r V hV
    constructor
    · intro x y
      simp only [ContinuousLinearMap.smul_apply, ← Complex.coe_smul, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal, hV.1]
    · intro x
      simp only [ContinuousLinearMap.smul_apply, ← Complex.coe_smul, map_smul, hV.2,smul_neg]

/-- a and b co-rotate at every time and belong to opposite spin sectors.
The scalar one-period condition on the whole background is separate. -/
structure Background (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  T : ℝ
  hT : 0 < T
  S : H →L[ℂ] H
  symmS : ∀ x y, ⟪S x,y⟫ = ⟪x,S y⟫
  square : ∀ x, S (S x) = x
  a : H
  b : H
  na : ‖a‖ = 1
  nb : ‖b‖ = 1
  up : S a = a
  down : S b = -b
  G : ℝ → H ≃ₗᵢ[ℂ] H
  init : ∀ x, G 0 x = x
  law : ∀ t s x, G (t+s) x = G t (G s x)
  strong : ∀ x, Continuous (fun t => G t x)
  longitudinal : ∀ t x, S (G t x) = G t (S x)
  cycle : ∃ z : ℂ, ∀ x, G T x = z • x
  resonant : ∀ t, ∃ z : ℂ, ‖z‖ = 1 ∧ G t a = z • a ∧ G t b = z • b

namespace Background
variable (B : Background H)

theorem orth : ⟪B.b,B.a⟫ = 0 := by
  have h := B.symmS B.b B.a
  rw [B.down, B.up, inner_neg_left] at h
  linear_combination -h / 2

def exchange : transverse B.S :=
  ⟨Resonant.block 1 B.a B.b, by
    constructor
    · intro x y
      simp only [Resonant.block_apply, Complex.ofReal_one,one_smul,inner_add_left,
        inner_add_right,inner_smul_left,inner_smul_right,inner_conj_symm]
      ring
    · intro x
      have ha := B.symmS B.a x
      have hb := B.symmS B.b x
      rw [B.up] at ha
      rw [B.down,inner_neg_left] at hb
      simp only [Resonant.block_apply, Complex.ofReal_one,one_smul, map_add, map_smul,
        B.up, B.down, ← hb, ← ha, neg_smul, smul_neg,neg_add,neg_neg]⟩

def mode : transverse B.S →L[ℝ] ℂ :=
  (((innerSL ℂ B.b).comp (ContinuousLinearMap.apply ℂ H B.a)).restrictScalars ℝ).comp
    (transverse B.S).subtypeL

theorem mode_apply (V : transverse B.S) : B.mode V = ⟪B.b,V.val B.a⟫ := rfl

theorem detected : B.mode B.exchange ≠ 0 := by
  rw [mode_apply]
  change ⟪B.b,Resonant.block 1 B.a B.b B.a⟫ ≠ 0
  simp [Resonant.block_apply,B.orth,inner_self_eq_norm_sq_to_K,B.na,B.nb]

theorem generic_modes :
    IsOpen {V | B.mode V ≠ 0} ∧ Dense {V | B.mode V ≠ 0} :=
  directions_open_dense B.detected

/-- Interaction picture for a static perturbation. -/
def rotating (V : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  (B.G t).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (V.comp (B.G t).toContinuousLinearEquiv.toContinuousLinearMap)

theorem rotating_apply (V : H →L[ℂ] H) (t : ℝ) (x : H) :
    B.rotating V t x = (B.G t).symm (V (B.G t x)) := rfl

theorem rotating_bound (V : H →L[ℂ] H) (t : ℝ) : ‖B.rotating V t‖ ≤ ‖V‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun x => ?_)
  rw [rotating_apply,LinearIsometryEquiv.norm_map]
  simpa only [LinearIsometryEquiv.norm_map] using V.le_opNorm (B.G t x)

theorem rotating_strong (V : H →L[ℂ] H) (x : H) :
    Continuous (fun t => B.rotating V t x) := by
  refine continuous_iff_continuousAt.mpr (fun s => ?_)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h : Continuous (fun t => V (B.G t x) - B.G t (B.rotating V s x)) :=
    (V.continuous.comp (B.strong x)).sub (B.strong _)
  have hz : V (B.G s x) - B.G s (B.rotating V s x) = 0 := by
    rw [rotating_apply,LinearIsometryEquiv.apply_symm_apply,sub_self]
  have hn := h.norm.tendsto s
  rw [hz,norm_zero] at hn
  refine hn.congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← (B.G t).norm_map (B.rotating V t x - B.rotating V s x),map_sub,
    B.rotating_apply V t, LinearIsometryEquiv.apply_symm_apply]

theorem rotating_symm (V : transverse B.S) (t : ℝ) (x y : H) :
    ⟪x,B.rotating V.val t y⟫ = ⟪B.rotating V.val t x,y⟫ := by
  rw [rotating_apply,rotating_apply, ← (B.G t).inner_map_eq_flip,
    (B.G t).symm.inner_map_eq_flip, LinearIsometryEquiv.symm_symm, V.property.1]

theorem rotating_mode (V : transverse B.S) (t : ℝ) :
    ⟪B.b,B.rotating V.val t B.a⟫ = B.mode V := by
  obtain ⟨z,hz,ha,hb⟩ := B.resonant t
  rw [rotating_apply, ← (B.G t).inner_map_eq_flip,ha,hb,map_smul,inner_smul_left,
    inner_smul_right,← mul_assoc,Complex.conj_mul',hz,mode_apply]
  simp

variable [CompleteSpace H]

def first (V : transverse B.S) (x : H) : H :=
  (-Complex.I) • (∫ t in (0:ℝ)..B.T, B.rotating V.val t x)

theorem first_element (V : transverse B.S) :
    ⟪B.b,B.first V B.a⟫ = -Complex.I * ((B.T:ℂ) * B.mode V) := by
  have h := (innerSL ℂ B.b).intervalIntegral_comp_comm
    ((B.rotating_strong V.val B.a).intervalIntegrable (μ := volume) 0 B.T)
  change (∫ t in (0:ℝ)..B.T, ⟪B.b,B.rotating V.val t B.a⟫) =
    ⟪B.b, (∫ t in (0:ℝ)..B.T, B.rotating V.val t B.a)⟫ at h
  simp_rw [B.rotating_mode] at h
  rw [first,inner_smul_right, ← h, intervalIntegral.integral_const,sub_zero,← Complex.coe_smul,smul_eq_mul]

theorem first_ne (V : transverse B.S) (hv : B.mode V ≠ 0) :
    ⟪B.b,B.first V B.a⟫ ≠ 0 := by
  rw [B.first_element]
  exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr B.hT.ne') hv)

#print axioms orth
#print axioms exchange
#print axioms detected
#print axioms generic_modes
#print axioms rotating_strong
#print axioms rotating_bound
#print axioms rotating_symm
#print axioms first_element
#print axioms first_ne
end Background
end Detector.Instability
