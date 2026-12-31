import StructuralInstability
import RayAnalytic

/-! Global genericity in the operator norm and in any real normed
parameter family of bounded perturbations with a detected direction. -/
open Filter Topology
open scoped ComplexInnerProductSpace
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1800000
noncomputable section
namespace Detector.Instability
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem coefficient_scale (W : ℝ → H →L[ℂ] H) (c : ℝ) (n : ℕ) (x : H) (T : ℝ) :
    dysonCoeff (fun t => (-Complex.I * (c:ℂ)) • W t) 0 n x T =
      ((c:ℂ)^n) • dysonCoeff (fun t => -Complex.I • W t) 0 n x T := by
  induction n generalizing T with
  | zero => simp [dysonCoeff]
  | succ n ih =>
    rw [dysonCoeff,dysonCoeff]
    simp_rw [ih]
    simp only [ContinuousLinearMap.smul_apply,map_smul,intervalIntegral.integral_smul]
    rw [pow_succ, mul_smul]
    simp only [smul_smul]
    congr 1
    ring

namespace Background
variable (B : Background H)

theorem amplitude_series (V : transverse B.S) :
    ∃ f : ℕ → ℂ, ∀ t : ℝ, HasSum (fun n => (t:ℂ)^n * f n) (B.amplitude (t • V)) := by
  refine ⟨fun n => ⟪B.b,dysonCoeff (fun s => -Complex.I • B.rotating V.val s)
    0 n B.a B.T⟫, fun t => ?_⟩
  rw [amplitude,step_smul]
  have h := (innerSL ℂ B.b).hasSum (B.ray_sum V t B.a)
  simpa only [Function.comp_def,coefficient_scale,map_smul,smul_eq_mul] using h

theorem analytic_ray (V : transverse B.S) :
    AnalyticOnNhd ℝ (fun t : ℝ => B.amplitude (t • V)) Set.univ := by
  obtain ⟨_,h⟩ := B.amplitude_series V
  exact analytic_of_ray_series h

theorem isolated_exceptions (V : transverse B.S) (hv : B.mode V ≠ 0) (s : ℝ) :
    ∀ᶠ c in 𝓝[≠] s, ¬B.RayReturn (c • V) ∧ ¬B.Returns (c • V) :=
  (eventually_ray_ne_at (B.analytic_ray V) (B.ray_nonzero V hv) s).mono
    (fun _ h => B.failure _ h)

theorem step_bound (V W : transverse B.S) (x : H) :
    ‖B.step V x - B.step W x‖ ≤ B.T * ‖V-W‖ * ‖x‖ := by
  have hd (t : ℝ) : ‖B.rotating V.val t - B.rotating W.val t‖ ≤ ‖V-W‖ := by
    have he : B.rotating V.val t - B.rotating W.val t = B.rotating (V-W).val t := by
      ext y
      simp only [ContinuousLinearMap.sub_apply,rotating_apply,Submodule.coe_sub,map_sub]
    rw [he]
    exact B.rotating_bound _ _
  have h := dyson_lipschitz B.hT (B.rotating_strong V.val)
    ⟨_,B.rotating_bound V.val⟩ (B.rotating_symm V)
    (B.rotating_strong W.val) ⟨_,B.rotating_bound W.val⟩ (B.rotating_symm W)
    (B.ray_sum V 1) (B.ray_sum W 1) hd x
  simpa only [abs_one,mul_one,step] using h

theorem step_continuous (x : H) : Continuous (fun V => B.step V x) := by
  refine continuous_iff_continuousAt.mpr fun W => ?_
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h : Continuous (fun V : transverse B.S => B.T * ‖V-W‖ * ‖x‖) := by
    fun_prop
  have ht := h.tendsto W
  rw [sub_self,norm_zero,mul_zero,zero_mul] at ht
  exact squeeze_zero (fun _ => norm_nonneg _) (fun V => B.step_bound V W x) ht

theorem amplitude_continuous : Continuous B.amplitude :=
  continuous_const.inner (B.step_continuous B.a)

theorem physical_continuous (x : H) : Continuous (fun V => B.physical V x) :=
  (B.G B.T).continuous.comp (B.step_continuous x)

theorem closed_returns : IsClosed {V | B.Returns V} := by
  have he : {V | B.Returns V} =
      ⋂ x : H, {V | B.physical V x = ⟪B.a,B.physical V B.a⟫ • x} := by
    ext V
    rw [Set.mem_iInter]
    constructor
    · rintro ⟨z,hz⟩ x
      change B.physical V x = ⟪B.a,B.physical V B.a⟫ • x
      simp [hz,inner_smul_right,inner_self_eq_norm_sq_to_K,B.na]
    · exact fun h => ⟨⟪B.a,B.physical V B.a⟫,h⟩
  rw [he]
  exact isClosed_iInter fun x => isClosed_eq (B.physical_continuous x)
    ((continuous_const.inner (B.physical_continuous B.a)).smul continuous_const)

theorem closed_ray : IsClosed {V | B.RayReturn V} := by
  have he : {V | B.RayReturn V} =
      {V | B.physical V B.a = ⟪B.a,B.physical V B.a⟫ • B.a} := by
    ext V
    constructor
    · rintro ⟨z,hz⟩
      change B.physical V B.a = ⟪B.a,B.physical V B.a⟫ • B.a
      simp [hz,inner_smul_right,inner_self_eq_norm_sq_to_K,B.na]
    · exact fun h => ⟨⟪B.a,B.physical V B.a⟫,h⟩
  rw [he]
  exact isClosed_eq (B.physical_continuous B.a)
    ((continuous_const.inner (B.physical_continuous B.a)).smul continuous_const)

theorem generic_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (J : P →L[ℝ] transverse B.S) {e : P} (he : B.mode (J e) ≠ 0) :
    IsOpen {p | B.amplitude (J p) ≠ 0} ∧ Dense {p | B.amplitude (J p) ≠ 0} := by
  have h := directions_open_dense (L := B.mode.comp J) (e := e) he
  refine ⟨isOpen_ne_fun (B.amplitude_continuous.comp J.continuous) continuous_const,
    dense_of_ray_series (f := fun p => B.amplitude (J p)) h.2 ?_ ?_⟩
  · intro p hp
    simp_rw [map_smul]
    exact B.ray_nonzero (J p) hp
  · intro p _
    simp_rw [map_smul]
    exact B.amplitude_series (J p)

theorem generic_transition :
    IsOpen {V | B.amplitude V ≠ 0} ∧ Dense {V | B.amplitude V ≠ 0} :=
  B.generic_family (ContinuousLinearMap.id ℝ _) (e := B.exchange) B.detected

/-- Both failures are open dense on the *entire* transverse space. -/
theorem global_instability :
    B.Returns 0 ∧
    (IsOpen {V | ¬B.RayReturn V} ∧ Dense {V | ¬B.RayReturn V}) ∧
    (IsOpen {V | ¬B.Returns V} ∧ Dense {V | ¬B.Returns V}) := by
  have h := B.generic_transition.2
  exact ⟨B.returns_zero,⟨B.closed_ray.isOpen_compl,h.mono fun V hv => (B.failure V hv).1⟩,
    ⟨B.closed_returns.isOpen_compl,h.mono fun V hv => (B.failure V hv).2⟩⟩

#print axioms coefficient_scale
#print axioms amplitude_series
#print axioms analytic_ray
#print axioms isolated_exceptions
#print axioms step_bound
#print axioms step_continuous
#print axioms closed_returns
#print axioms closed_ray
#print axioms generic_family
#print axioms generic_transition
#print axioms global_instability
end Background
end Detector.Instability
