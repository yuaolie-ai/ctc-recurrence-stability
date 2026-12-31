import GeneralFamily
import ScalarCriterion

/-! The spin-independent theorem. The integrated interaction need
only be nonscalar at one direction of the allowed linear family. -/
open Filter Topology Detector.Return Detector.Instability
open scoped ComplexInnerProductSpace
set_option maxHeartbeats 1200000
noncomputable section
namespace Detector.General.Family
variable {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup P] [NormedSpace ℝ P] (B : Family H P) (a b : H)

def amplitude (p : P) : ℂ := ⟪b,B.step p a⟫
def RayReturn (p : P) : Prop := ∃ z : ℂ, B.physical p a = z • a

theorem failure (ho : ⟪b,a⟫ = 0) (V : P) (h : B.amplitude a b V ≠ 0) :
    ¬B.RayReturn a V ∧ ¬B.Returns V := by
  have hf : ¬B.RayReturn a V := by
    rintro ⟨w,hw⟩
    obtain ⟨z,hz,hp⟩ := B.physical_phase V
    have he := congrArg (fun x => ⟪b,x⟫) hw
    dsimp only at he
    rw [hp,inner_smul_right,inner_smul_right,ho,mul_zero] at he
    exact mul_ne_zero hz h he
  exact ⟨hf,fun ⟨z,hz⟩ => hf ⟨z,hz a⟩⟩

theorem amplitude_diff (V : P) :
    HasDerivAt (fun c : ℝ => B.amplitude a b (c • V)) ⟪b,B.first V a⟫ 0 := by
  have h := (hasDerivAt_const (0:ℝ) b).inner ℂ (B.step_diff V a)
  simpa only [inner_zero_left,zero_add,add_zero] using h

theorem ray_nonzero (V : P) (hv : B.mode a b V ≠ 0) :
    ∀ᶠ c in 𝓝[≠] (0:ℝ), B.amplitude a b (c • V) ≠ 0 :=
  (B.amplitude_diff a b V).eventually_ne (c := 0) (B.first_ne a b V hv)

theorem broken_on_ray (ho : ⟪b,a⟫ = 0) (V : P) (hv : B.mode a b V ≠ 0) :
    ∀ᶠ c in 𝓝[≠] (0:ℝ), ¬B.RayReturn a (c • V) ∧ ¬B.Returns (c • V) :=
  (B.ray_nonzero a b V hv).mono (fun _ h => B.failure a b ho _ h)

theorem uniform_gap (hna : ‖a‖ = 1) (hnb : ‖b‖ = 1) (ho : ⟪b,a⟫ = 0)
    {κ : Type*} (basis : HilbertBasis κ ℂ H)
    (V : P) (hv : B.mode a b V ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ c in 𝓝[≠] (0:ℝ), ∀ σ ∈ recurrent basis (B.physical (c • V)),
      d ≤ singularNorm (rankOne a - σ) / 2 := by
  have h0 : ∀ x, B.step ((0:ℝ) • V) x = x := by simp only [zero_smul,B.step_zero,forall_const]
  obtain ⟨d,hd,hh⟩ := fixed_trace_gap (U := fun c : ℝ => B.step (c • V))
    basis hna hnb ho h0 (B.step_diff V a) (B.step_diff V b) (B.first_ne a b V hv)
  refine ⟨d,hd,?_⟩
  filter_upwards [hh] with c hc
  obtain ⟨z,hz,hp⟩ := B.physical_phase (c • V)
  rw [phase_fixed basis hz hp]
  exact hc

theorem amplitude_series (V : P) :
    ∃ f : ℕ → ℂ, ∀ t : ℝ, HasSum (fun n => (t:ℂ)^n * f n) (B.amplitude a b (t • V)) := by
  refine ⟨fun n => ⟪b,dysonCoeff (fun s => -Complex.I • rotating B.G (B.J V) s)
    0 n a B.T⟫, fun t => ?_⟩
  rw [amplitude,step_smul]
  have h := (innerSL ℂ b).hasSum (B.ray_sum V t a)
  simpa only [Function.comp_def,coefficient_scale,map_smul,smul_eq_mul] using h

theorem analytic_ray (V : P) :
    AnalyticOnNhd ℝ (fun t : ℝ => B.amplitude a b (t • V)) Set.univ := by
  obtain ⟨_,h⟩ := B.amplitude_series a b V
  exact analytic_of_ray_series h

theorem isolated_exceptions (ho : ⟪b,a⟫ = 0) (V : P) (hv : B.mode a b V ≠ 0) (s : ℝ) :
    ∀ᶠ c in 𝓝[≠] s, ¬B.RayReturn a (c • V) ∧ ¬B.Returns (c • V) :=
  (eventually_ray_ne_at (B.analytic_ray a b V) (B.ray_nonzero a b V hv) s).mono
    (fun _ h => B.failure a b ho _ h)

theorem closed_ray (hna : ‖a‖ = 1) : IsClosed {V | B.RayReturn a V} := by
  have he : {V | B.RayReturn a V} =
      {V | B.physical V a = ⟪a,B.physical V a⟫ • a} := by
    ext V
    constructor
    · rintro ⟨z,hz⟩
      change B.physical V a = ⟪a,B.physical V a⟫ • a
      simp [hz,inner_smul_right,inner_self_eq_norm_sq_to_K,hna]
    · exact fun h => ⟨⟪a,B.physical V a⟫,h⟩
  rw [he]
  exact isClosed_eq (B.physical_continuous a)
    ((continuous_const.inner (B.physical_continuous a)).smul continuous_const)

theorem detected_family (hna : ‖a‖ = 1) (ho : ⟪b,a⟫ = 0) {p : P}
    (hw : B.mode a b p ≠ 0) :
    (IsOpen {q | ¬B.RayReturn a q} ∧ Dense {q | ¬B.RayReturn a q}) ∧
    (IsOpen {q | ¬B.Returns q} ∧ Dense {q | ¬B.Returns q}) := by
  have h : Dense {q | B.amplitude a b q ≠ 0} :=
    dense_of_analytic_rays (directions_open_dense hw).2 (B.ray_nonzero a b)
      (fun q _ => B.analytic_ray a b q)
  exact ⟨⟨(B.closed_ray a hna).isOpen_compl,h.mono fun q hq => (B.failure a b ho q hq).1⟩,
    ⟨(B.closed_returns a hna).isOpen_compl,h.mono fun q hq => (B.failure a b ho q hq).2⟩⟩

/-- One noncentral integrated perturbation suffices. The tested state
is fixed before the open dense set of directions is chosen. -/
theorem general_instability {p : P} (hw : ¬ ∃ z : ℂ, ∀ x, B.K p x = z • x) :
    B.Returns 0 ∧ IsOpen {q | ¬B.Returns q} ∧ Dense {q | ¬B.Returns q} ∧
    ∃ a b : H, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪b,a⟫ = 0 ∧
      IsOpen {q | ¬B.RayReturn a q} ∧ Dense {q | ¬B.RayReturn a q} ∧
      IsOpen {q | B.mode a b q ≠ 0} ∧ Dense {q | B.mode a b q ≠ 0} ∧
      ∀ q : P, B.mode a b q ≠ 0 →
        (∀ s : ℝ, ∀ᶠ c in 𝓝[≠] s, ¬B.RayReturn a (c • q) ∧ ¬B.Returns (c • q)) ∧
        ∀ {κ : Type*} (basis : HilbertBasis κ ℂ H),
          ∃ d : ℝ, 0 < d ∧ ∀ᶠ c in 𝓝[≠] (0:ℝ), ∀ σ ∈ recurrent basis (B.physical (c • q)),
            d ≤ singularNorm (rankOne a - σ) / 2 := by
  obtain ⟨x,y,hx,hy,ho,hm⟩ := (nonscalar_iff (B.K p)).mp hw
  have he : B.mode x y p ≠ 0 := hm
  obtain ⟨hr,hg⟩ := B.detected_family x y hx ho he
  have hd := directions_open_dense he
  exact ⟨B.returns_zero,hg.1,hg.2,x,y,hx,hy,ho,hr.1,hr.2,hd.1,hd.2,fun q hq =>
    ⟨B.isolated_exceptions x y ho q hq,fun basis => B.uniform_gap x y hx hy ho basis q hq⟩⟩

#print axioms failure
#print axioms amplitude_diff
#print axioms broken_on_ray
#print axioms uniform_gap
#print axioms analytic_ray
#print axioms isolated_exceptions
#print axioms detected_family
#print axioms general_instability
end Detector.General.Family
