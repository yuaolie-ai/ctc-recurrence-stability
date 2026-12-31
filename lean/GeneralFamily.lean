import Average
import GlobalInstability

/-! A bounded linear parameter family. There is no spin, energy
degeneracy, or restriction to transverse interactions in this file. -/
open Filter Topology Detector.Return Detector.Instability
open scoped ComplexInnerProductSpace
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1400000
noncomputable section
namespace Detector.General
structure Family (H P : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup P] [NormedSpace ℝ P] where
  T : ℝ
  hT : 0 < T
  G : ℝ → H ≃ₗᵢ[ℂ] H
  hc : ∀ x, Continuous (fun t => G t x)
  init : ∀ x, G 0 x = x
  cycle : ∃ z : ℂ, z ≠ 0 ∧ ∀ x, G T x = z • x
  J : P →L[ℝ] (H →L[ℂ] H)
  hs : ∀ p x y, ⟪x,J p y⟫ = ⟪J p x,y⟫

namespace Family
variable {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup P] [NormedSpace ℝ P] (B : Family H P)

def K : P →L[ℝ] (H →L[ℂ] H) := (average B.G B.T B.hc).comp B.J

theorem K_apply (p : P) (x : H) :
    B.K p x = ∫ t in (0:ℝ)..B.T, rotating B.G (B.J p) t x :=
  average_apply B.G B.T B.hc (B.J p) x

def mode (a b : H) : P →L[ℝ] ℂ :=
  (((innerSL ℂ b).comp (ContinuousLinearMap.apply ℂ H a)).restrictScalars ℝ).comp B.K

theorem mode_apply (a b : H) (p : P) : B.mode a b p = ⟪b,B.K p a⟫ := rfl

def first (p : P) (x : H) : H := -Complex.I • B.K p x

theorem first_ne (a b : H) (p : P) (hp : B.mode a b p ≠ 0) :
    ⟪b,B.first p a⟫ ≠ 0 := by
  rw [first,inner_smul_right]
  exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hp

variable [CompleteSpace H]

theorem family_exists (V : P) :
    ∃ U : ℝ → H ≃ₗᵢ[ℂ] H,
      (∀ (c : ℝ) x, HasSum (fun n => dysonCoeff (fun t => (-Complex.I * (c:ℂ)) •
        rotating B.G (B.J V) t) 0 n x B.T) (U c x)) ∧
      (∀ x, U 0 x = x) ∧
      (∀ x, HasDerivAt (fun c => U c x) (B.first V x) 0) := by
  simp_rw [first,K_apply]
  exact strong_dyson B.hT _ (rotating_strong B.G B.hc (B.J V)) ⟨‖(B.J V)‖,rotating_bound B.G (B.J V)⟩
    (fun t x => rotating_symm B.G (B.J V) (B.hs V) t x x)

def ray (V : P) : ℝ → H ≃ₗᵢ[ℂ] H := (B.family_exists V).choose
def step (V : P) : H ≃ₗᵢ[ℂ] H := B.ray V 1
def physical (V : P) : H ≃ₗᵢ[ℂ] H := (B.step V).trans (B.G B.T)
def Returns (V : P) : Prop := ∃ z : ℂ, ∀ x, B.physical V x = z • x

theorem ray_sum (V : P) (c : ℝ) (x : H) :
    HasSum (fun n => dysonCoeff (fun t => (-Complex.I * (c:ℂ)) •
      rotating B.G (B.J V) t) 0 n x B.T) (B.ray V c x) :=
  (B.family_exists V).choose_spec.1 c x

theorem step_smul (V : P) (c : ℝ) : B.step (c • V) = B.ray V c := by
  have hh : (fun t => (-Complex.I * ((1:ℝ):ℂ)) • rotating B.G (B.J (c • V)) t) =
      (fun t => (-Complex.I * (c:ℂ)) • rotating B.G (B.J V) t) := by
    funext t
    ext x
    simp only [ContinuousLinearMap.smul_apply,rotating_apply,
      ← Complex.coe_smul,map_smul,Complex.ofReal_one,mul_one,mul_smul]
  ext x
  have h := B.ray_sum (c • V) 1 x
  rw [hh] at h
  exact h.unique (B.ray_sum V c x)

theorem step_zero (x : H) : B.step 0 x = x := by
  have h := B.step_smul 0 0
  rw [zero_smul] at h
  rw [h]
  exact (B.family_exists 0).choose_spec.2.1 x

theorem step_diff (V : P) (x : H) :
    HasDerivAt (fun c : ℝ => B.step (c • V) x) (B.first V x) 0 := by
  simp_rw [B.step_smul]
  exact (B.family_exists V).choose_spec.2.2 x

theorem physical_phase (V : P) :
    ∃ z : ℂ, z ≠ 0 ∧ ∀ x, B.physical V x = z • B.step V x := by
  obtain ⟨z,hn,hz⟩ := B.cycle
  exact ⟨z,hn,fun x => hz _⟩

theorem returns_zero : B.Returns 0 := by
  obtain ⟨z,_,hz⟩ := B.physical_phase 0
  exact ⟨z,fun x => by rw [hz,B.step_zero]⟩

theorem step_bound (V W : P) (x : H) :
    ‖B.step V x - B.step W x‖ ≤ B.T * ‖B.J (V-W)‖ * ‖x‖ := by
  have hd (t : ℝ) : ‖rotating B.G (B.J V) t - rotating B.G (B.J W) t‖ ≤ ‖B.J (V-W)‖ := by
    have he : rotating B.G (B.J V) t - rotating B.G (B.J W) t = rotating B.G (B.J (V-W)) t := by
      ext y
      simp only [ContinuousLinearMap.sub_apply,rotating_apply,map_sub]
    rw [he]
    exact rotating_bound B.G _ _
  have h := dyson_lipschitz B.hT (rotating_strong B.G B.hc (B.J V))
    ⟨_,rotating_bound B.G (B.J V)⟩ (rotating_symm B.G (B.J V) (B.hs V))
    (rotating_strong B.G B.hc (B.J W)) ⟨_,rotating_bound B.G (B.J W)⟩ (rotating_symm B.G (B.J W) (B.hs W))
    (B.ray_sum V 1) (B.ray_sum W 1) hd x
  simpa only [abs_one,mul_one,step] using h

theorem step_continuous (x : H) : Continuous (fun V => B.step V x) := by
  refine continuous_iff_continuousAt.mpr fun W => ?_
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h : Continuous (fun V : P => B.T * ‖B.J (V-W)‖ * ‖x‖) := by
    fun_prop
  have ht := h.tendsto W
  rw [sub_self,map_zero,norm_zero,mul_zero,zero_mul] at ht
  exact squeeze_zero (fun _ => norm_nonneg _) (fun V => B.step_bound V W x) ht

theorem physical_continuous (x : H) : Continuous (fun V => B.physical V x) :=
  (B.G B.T).continuous.comp (B.step_continuous x)

theorem closed_returns (a : H) (na : ‖a‖ = 1) : IsClosed {V | B.Returns V} := by
  have he : {V | B.Returns V} =
      ⋂ x : H, {V | B.physical V x = ⟪a,B.physical V a⟫ • x} := by
    ext V
    rw [Set.mem_iInter]
    constructor
    · rintro ⟨z,hz⟩ x
      change B.physical V x = ⟪a,B.physical V a⟫ • x
      simp [hz,inner_smul_right,inner_self_eq_norm_sq_to_K,na]
    · exact fun h => ⟨⟪a,B.physical V a⟫,h⟩
  rw [he]
  exact isClosed_iInter fun x => isClosed_eq (B.physical_continuous x)
    ((continuous_const.inner (B.physical_continuous a)).smul continuous_const)

#print axioms K_apply
#print axioms family_exists
#print axioms step_smul
#print axioms step_diff
#print axioms returns_zero
#print axioms step_bound
#print axioms closed_returns
end Family
end Detector.General
