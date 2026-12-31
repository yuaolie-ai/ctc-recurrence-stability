import ResonantBackground
import StrongDyson
import FixedGap

/-! From a static transverse perturbation to failure of exact one-period
recurrence, including the physical phase and the trace distance. -/
open Filter Topology Detector.Return
open scoped ComplexInnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000
noncomputable section
namespace Detector.Instability.Background
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (B : Background H)

theorem family_exists (V : transverse B.S) :
    ∃ U : ℝ → H ≃ₗᵢ[ℂ] H,
      (∀ (c : ℝ) x, HasSum (fun n => dysonCoeff (fun t => (-Complex.I * (c:ℂ)) •
        B.rotating V.val t) 0 n x B.T) (U c x)) ∧
      (∀ x, U 0 x = x) ∧
      (∀ x, HasDerivAt (fun c => U c x) (B.first V x) 0) :=
  strong_dyson B.hT _ (B.rotating_strong V.val) ⟨‖V.val‖,B.rotating_bound V.val⟩
    (fun t x => B.rotating_symm V t x x)

def ray (V : transverse B.S) : ℝ → H ≃ₗᵢ[ℂ] H := (B.family_exists V).choose
def step (V : transverse B.S) : H ≃ₗᵢ[ℂ] H := B.ray V 1
def physical (V : transverse B.S) : H ≃ₗᵢ[ℂ] H := (B.step V).trans (B.G B.T)
def amplitude (V : transverse B.S) : ℂ := ⟪B.b,B.step V B.a⟫
def Returns (V : transverse B.S) : Prop := ∃ z : ℂ, ∀ x, B.physical V x = z • x
def RayReturn (V : transverse B.S) : Prop := ∃ z : ℂ, B.physical V B.a = z • B.a

theorem ray_sum (V : transverse B.S) (c : ℝ) (x : H) :
    HasSum (fun n => dysonCoeff (fun t => (-Complex.I * (c:ℂ)) •
      B.rotating V.val t) 0 n x B.T) (B.ray V c x) :=
  (B.family_exists V).choose_spec.1 c x

theorem step_smul (V : transverse B.S) (c : ℝ) : B.step (c • V) = B.ray V c := by
  have hh : (fun t => (-Complex.I * ((1:ℝ):ℂ)) • B.rotating (c • V).val t) =
      (fun t => (-Complex.I * (c:ℂ)) • B.rotating V.val t) := by
    funext t
    ext x
    simp only [ContinuousLinearMap.smul_apply,rotating_apply,Submodule.coe_smul_of_tower,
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

theorem step_diff (V : transverse B.S) (x : H) :
    HasDerivAt (fun c : ℝ => B.step (c • V) x) (B.first V x) 0 := by
  simp_rw [B.step_smul]
  exact (B.family_exists V).choose_spec.2.2 x

theorem physical_phase (V : transverse B.S) :
    ∃ z : ℂ, z ≠ 0 ∧ ∀ x, B.physical V x = z • B.step V x := by
  obtain ⟨z,hz⟩ := B.cycle
  refine ⟨z,?_,fun x => hz _⟩
  intro h
  have hn := congrArg norm (hz B.a)
  simp [h,B.na] at hn

theorem returns_zero : B.Returns 0 := by
  obtain ⟨z,_,hz⟩ := B.physical_phase 0
  exact ⟨z,fun x => by rw [hz,B.step_zero]⟩

theorem failure (V : transverse B.S) (h : B.amplitude V ≠ 0) :
    ¬B.RayReturn V ∧ ¬B.Returns V := by
  have hf : ¬B.RayReturn V := by
    rintro ⟨w,hw⟩
    obtain ⟨z,hz,hp⟩ := B.physical_phase V
    have he := congrArg (fun x => ⟪B.b,x⟫) hw
    dsimp only at he
    rw [hp,inner_smul_right,inner_smul_right,B.orth,mul_zero] at he
    exact mul_ne_zero hz h he
  exact ⟨hf,fun ⟨z,hz⟩ => hf ⟨z,hz B.a⟩⟩

theorem amplitude_diff (V : transverse B.S) :
    HasDerivAt (fun c : ℝ => B.amplitude (c • V)) ⟪B.b,B.first V B.a⟫ 0 := by
  have h := (hasDerivAt_const (0:ℝ) B.b).inner ℂ (B.step_diff V B.a)
  simpa only [inner_zero_left,zero_add,add_zero] using h

theorem ray_nonzero (V : transverse B.S) (hv : B.mode V ≠ 0) :
    ∀ᶠ c in 𝓝[≠] (0:ℝ), B.amplitude (c • V) ≠ 0 :=
  (B.amplitude_diff V).eventually_ne (c := 0) (B.first_ne V hv)

theorem broken_on_ray (V : transverse B.S) (hv : B.mode V ≠ 0) :
    ∀ᶠ c in 𝓝[≠] (0:ℝ), ¬B.RayReturn (c • V) ∧ ¬B.Returns (c • V) :=
  (B.ray_nonzero V hv).mono (fun _ h => B.failure _ h)

theorem unstable :
    B.Returns 0 ∧ AccPt (0 : transverse B.S) (𝓟 {V | ¬B.Returns V}) ∧
    (0 : transverse B.S) ∉ interior {V | B.Returns V} := by
  refine ⟨B.returns_zero,?_⟩
  simpa only [not_not] using structural_instability (Bad := fun V => ¬B.Returns V)
    B.detected (fun V hV => (B.broken_on_ray V hV).mono (fun _ h => h.2))

theorem uniform_gap {κ : Type*} (basis : HilbertBasis κ ℂ H)
    (V : transverse B.S) (hv : B.mode V ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ c in 𝓝[≠] (0:ℝ), ∀ σ ∈ recurrent basis (B.physical (c • V)),
      d ≤ singularNorm (rankOne B.a - σ) / 2 := by
  have h0 : ∀ x, B.step ((0:ℝ) • V) x = x := by simp only [zero_smul,B.step_zero,forall_const]
  obtain ⟨d,hd,hh⟩ := fixed_trace_gap (U := fun c : ℝ => B.step (c • V))
    basis B.na B.nb B.orth h0 (B.step_diff V B.a) (B.step_diff V B.b) (B.first_ne V hv)
  refine ⟨d,hd,?_⟩
  filter_upwards [hh] with c hc
  obtain ⟨z,hz,hp⟩ := B.physical_phase (c • V)
  rw [phase_fixed basis hz hp]
  exact hc

#print axioms family_exists
#print axioms step_smul
#print axioms step_zero
#print axioms step_diff
#print axioms returns_zero
#print axioms failure
#print axioms amplitude_diff
#print axioms broken_on_ray
#print axioms unstable
#print axioms uniform_gap
end Detector.Instability.Background
