import AffineEvolution
import AllTimeDyson

/-!
# Construction of the perturbed physical group

Starting only with the free strongly continuous unitary group and a
bounded symmetric perturbation, solve the nonautonomous equation in
the interaction picture. Prove its covariance and the group law in the
laboratory frame. The domain is identified by a two-way equivalence
of strong derivatives, without supposing the perturbed group given.
-/
open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace Interval
noncomputable section
set_option maxHeartbeats 1300000
namespace Detector.General.Affine
open Detector.Generator Detector.Instability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {K : H → H → Prop} {U : ℝ → H ≃ₗᵢ[ℂ] H}
  (hU : Autonomous K U) (V : H →L[ℂ] H) (hs : ∀ x y, ⟪x,V y⟫ = ⟪V x,y⟫)

local notation "A" => (fun t => -Complex.I • rotating U V t)

include hU in
theorem covariance (s r : ℝ) (x : H) : U s (A (r+s) x) = A r (U s x) := by
  apply (U r).injective
  simp only [ContinuousLinearMap.smul_apply,rotating_apply,map_smul]
  rw [← hU.add,LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply,hU.add]

include hs in
theorem skew (U : ℝ → H ≃ₗᵢ[ℂ] H) (t : ℝ) (x : H) :
    ⟪x,(-Complex.I • rotating U V t) x⟫ + ⟪(-Complex.I • rotating U V t) x,x⟫ = 0 := by
  simp only [ContinuousLinearMap.smul_apply,inner_smul_right,inner_smul_left,map_neg,
    Complex.conj_I,rotating_symm U V hs]
  ring

theorem kernel_bound (U : ℝ → H ≃ₗᵢ[ℂ] H) (t : ℝ) :
    ‖-Complex.I • rotating U V t‖ ≤ ‖V‖ := by
  simpa only [Complex.ofReal_one,mul_one,abs_one,one_mul] using
    interaction_bound (rotating_bound U V) 1 t

include hU in
theorem kernel_strong (x : H) : Continuous (fun t => A t x) :=
  (rotating_strong U hU.strong V x).const_smul _

variable [CompleteSpace H]
/-- The sum of the ordered integrals before returning to the lab frame. -/
def interaction (hU : Autonomous K U) (V : H →L[ℂ] H) (t : ℝ) : H →ₗ[ℂ] H :=
  strongEvolution (kernel_strong hU V) (kernel_bound V U) 0 t

theorem interaction_eq (x : H) (t : ℝ) :
    HasSum (fun n => dysonCoeff A 0 n x t) (interaction hU V t x) :=
  (dysonCoeff_summable (kernel_bound V U) 0 x t).hasSum

theorem interaction_zero (x : H) : interaction hU V 0 x = x :=
  strongEvolution_base (kernel_strong hU V) (kernel_bound V U) _ _

theorem interaction_deriv (x : H) (t : ℝ) :
    HasDerivAt (fun r => interaction hU V r x) (A t (interaction hU V t x)) t :=
  strong_time_deriv (kernel_strong hU V) (kernel_bound V U) 0 x t

include hs
theorem interaction_norm (x : H) (t : ℝ) : ‖interaction hU V t x‖ = ‖x‖ := by
  simpa only [interaction_zero] using skew_norm_all A (skew V hs U)
    (fun r => interaction hU V r x) (interaction_deriv hU V x) t

theorem cocycle (x : H) (t s : ℝ) :
    U s (interaction hU V (t+s) x) =
      interaction hU V t (U s (interaction hU V s x)) := by
  let y := U s (interaction hU V s x)
  let f := fun r => U s (interaction hU V (r+s) x) - interaction hU V r y
  have df (r : ℝ) : HasDerivAt f (A r (f r)) r := by
    have dh : HasDerivAt (fun u => interaction hU V (u+s) x)
        (A (r+s) (interaction hU V (r+s) x)) r := by
      simpa only [one_smul] using
        (interaction_deriv hU V x (r+s)).scomp r ((hasDerivAt_id' r).add_const s)
    have dg : HasDerivAt (fun u => U s (interaction hU V (u+s) x))
        (U s (A (r+s) (interaction hU V (r+s) x))) r :=
      ((U s : H →L[ℂ] H).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r dh
    rw [covariance hU V] at dg
    dsimp only [f]
    rw [map_sub]
    exact dg.sub (interaction_deriv hU V y r)
  simpa only [f,y,zero_add,interaction_zero,sub_self,norm_zero,norm_eq_zero,sub_eq_zero] using
    skew_norm_all A (skew V hs U) f df t

def lab (t : ℝ) : H →ₗ[ℂ] H := (U t).toLinearEquiv.toLinearMap.comp (interaction hU V t)
omit hs in
theorem lab_zero (x : H) : lab hU V 0 x = x := by
  change U 0 (interaction hU V 0 x) = x
  rw [interaction_zero,hU.zero]

theorem lab_add (t s : ℝ) (x : H) : lab hU V (t+s) x = lab hU V t (lab hU V s x) := by
  change U (t+s) (interaction hU V (t+s) x) = U t (interaction hU V t (U s (interaction hU V s x)))
  rw [hU.add,cocycle hU V hs]

/-- Unitary orbit by the inverse-at-minus-time identity. -/
def perturbed (hU : Autonomous K U) (V : H →L[ℂ] H)
    (hs : ∀ x y, ⟪x,V y⟫ = ⟪V x,y⟫) (t : ℝ) : H ≃ₗᵢ[ℂ] H where
  toLinearEquiv := LinearEquiv.ofLinear (lab hU V t) (lab hU V (-t))
    (by ext x; simp only [LinearMap.comp_apply,← lab_add hU V hs,
      add_neg_cancel,lab_zero,LinearMap.id_apply])
    (by ext x; simp only [LinearMap.comp_apply,← lab_add hU V hs,
      neg_add_cancel,lab_zero,LinearMap.id_apply])
  norm_map' x := by
    change ‖U t (interaction hU V t x)‖ = ‖x‖
    rw [LinearIsometryEquiv.norm_map,interaction_norm hU V hs]

theorem perturbed_apply (t : ℝ) (x : H) :
    perturbed hU V hs t x = U t (interaction hU V t x) := rfl

theorem perturbed_continuous (x : H) : Continuous (fun t => perturbed hU V hs t x) := by
  have hb (t : ℝ) : ‖(U t : H →L[ℂ] H)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x =>
      (U t).norm_map x |>.trans_le (one_mul _).symm.le)
  have hc : Continuous (fun t => interaction hU V t x) :=
    continuous_iff_continuousAt.mpr (fun t => (interaction_deriv hU V x t).continuousAt)
  exact strong_apply (G := fun t => (U t : H →L[ℂ] H)) hU.strong hb hc

/-- Although the two separate derivatives may not exist, their orbit
difference always has a derivative at the identity. -/
theorem difference_deriv (x : H) :
    HasDerivAt (fun t => perturbed hU V hs t x - U t x) (-Complex.I • V x) 0 := by
  have hz (y : H) : (U 0).symm y = y := (U 0).injective (by
    rw [LinearIsometryEquiv.apply_symm_apply,hU.zero])
  have d := interaction_deriv hU V x 0
  simp only [ContinuousLinearMap.smul_apply,interaction_zero,rotating_apply,hU.zero,hz] at d
  rw [hasDerivAt_iff_tendsto_slope_zero] at d ⊢
  simp only [zero_add,interaction_zero,perturbed_apply,hU.zero,sub_self,sub_zero] at d ⊢
  have ht := ((hU.strong (-Complex.I • V x)).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  rw [hU.zero] at ht
  apply ht.congr_dist
  rw [tendsto_iff_dist_tendsto_zero] at d
  refine d.congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  have he (w : H) : U t (t⁻¹ • w) = t⁻¹ • U t w :=
    (U t : H →L[ℂ] H).map_smul_of_tower _ _
  rw [← map_sub,← he,(U t).isometry.dist_eq,dist_comm]

theorem generator_iff (x y : H) :
    K x (y - V x) ↔ HasDerivAt (fun t => perturbed hU V hs t x) (-Complex.I • y) 0 := by
  rw [hU.generator]
  have hd := difference_deriv hU V hs x
  constructor
  · intro h
    simpa only [sub_add_cancel,← smul_add,add_sub_cancel] using hd.add h
  · intro h
    simpa only [sub_sub_cancel,← smul_sub] using h.sub hd

theorem perturbed_autonomous :
    Autonomous (fun x y => K x (y - V x)) (perturbed hU V hs) :=
  ⟨lab_zero hU V,lab_add hU V hs,perturbed_continuous hU V hs,generator_iff hU V hs⟩

include hU in
theorem perturbed_group : ∃ G, Autonomous (fun x y => K x (y - V x)) G :=
  ⟨_,perturbed_autonomous hU V hs⟩
omit hs

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

include hU in
theorem affine_exists (J : P →L[ℝ] (H →L[ℂ] H)) (hJ : ∀ p x y, ⟪x,J p y⟫ = ⟪J p x,y⟫) :
    ∃ G : P → ℝ → H ≃ₗᵢ[ℂ] H, ∀ p, Autonomous (fun x y => K x (y - J p x)) (G p) :=
  ⟨fun p => perturbed hU (J p) (hJ p),fun p => perturbed_autonomous hU (J p) (hJ p)⟩

#print axioms covariance
#print axioms skew
#print axioms kernel_bound
#print axioms kernel_strong
#print axioms interaction_eq
#print axioms interaction_zero
#print axioms interaction_deriv
#print axioms interaction_norm
#print axioms cocycle
#print axioms lab_zero
#print axioms lab_add
#print axioms perturbed_apply
#print axioms perturbed_continuous
#print axioms difference_deriv
#print axioms generator_iff
#print axioms perturbed_autonomous
#print axioms perturbed_group
#print axioms affine_exists
end Detector.General.Affine
