import Window

/-! A switched bounded perturbation on a strongly continuous unitary
background. No scalar or periodic endpoint is assumed. -/
open Filter Topology MeasureTheory
open Detector.General Detector.Instability Detector.Return
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Pulse

structure Probe (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  T : ℝ
  positive : 0 < T
  G : ℝ → H ≃ₗᵢ[ℂ] H
  cont : ∀ x, Continuous (fun t => G t x)
  init : ∀ x, G 0 x = x
  V : H →L[ℂ] H
  herm : ∀ x y, ⟪x,V y⟫ = ⟪V x,y⟫

structure Gate (T : ℝ) where
  f : ℝ → ℝ
  cont : Continuous f
  pos : ∀ t, 0 ≤ f t
  off : ∀ t, t ∉ Set.Ioo 0 T → f t = 0
  on : ∃ t, 0 < f t

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Probe
variable (B : Probe H) (p : Gate B.T)

def W (t : ℝ) := (p.f t : ℂ) • rotating B.G B.V t

theorem strong (x : H) : Continuous (fun t => B.W p t x) :=
  (Complex.continuous_ofReal.comp p.cont).smul (rotating_strong B.G B.cont B.V x)

theorem symmetric (t : ℝ) (x : H) : ⟪x,B.W p t x⟫ = ⟪B.W p t x,x⟫ := by
  simp only [W,ContinuousLinearMap.smul_apply,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,rotating_symm B.G B.V B.herm t x x]

theorem bounded : ∃ M : ℝ, ∀ t, ‖B.W p t‖ ≤ M := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := B.T)).exists_bound_of_continuousOn
    p.cont.continuousOn
  refine ⟨max C 0 * ‖B.V‖, fun t => ?_⟩
  have hf : ‖p.f t‖ ≤ max C 0 := by
    by_cases ht : t ∈ Set.Ioo 0 B.T
    · exact (hC t (Set.Ioo_subset_Icc_self ht)).trans (le_max_left _ _)
    · rw [p.off t ht,norm_zero]
      exact le_max_right _ _
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  simp only [W,ContinuousLinearMap.smul_apply,norm_smul,Complex.norm_real,rotating_apply,LinearIsometryEquiv.norm_map]
  rw [mul_assoc]
  refine mul_le_mul hf ?_ (norm_nonneg _) (le_max_right _ _)
  simpa only [LinearIsometryEquiv.norm_map] using B.V.le_opNorm (B.G t x)

variable [CompleteSpace H]
def K (x : H) := ∫ t in (0:ℝ)..B.T, B.W p t x

def U (c : ℝ) : H ≃ₗᵢ[ℂ] H :=
  (strong_dyson B.positive (B.W p) (B.strong p) (B.bounded p) (B.symmetric p)).choose c

def total (c : ℝ) := (B.U p c).trans (B.G B.T)

def Returns (a : H) (c : ℝ) : Prop := ∃ z : ℂ, B.total p c a = z • a

theorem series (c : ℝ) (x : H) :
    HasSum (fun n => dysonCoeff (fun t => (-Complex.I * (c:ℂ)) • B.W p t)
      0 n x B.T) (B.U p c x) :=
  (strong_dyson B.positive (B.W p) (B.strong p) (B.bounded p) (B.symmetric p)).choose_spec.1 c x

theorem initU (x : H) : B.U p 0 x = x :=
  (strong_dyson B.positive (B.W p) (B.strong p) (B.bounded p) (B.symmetric p)).choose_spec.2.1 x

theorem derivative (x : H) :
    HasDerivAt (fun c => B.U p c x) ((-Complex.I) • B.K p x) 0 :=
  (strong_dyson B.positive (B.W p) (B.strong p) (B.bounded p) (B.symmetric p)).choose_spec.2.2 x

theorem matrix_element (a b : H) :
    ⟪b,B.K p a⟫ = ∫ t in (0:ℝ)..B.T, (p.f t : ℂ)*⟪b,rotating B.G B.V t a⟫ := by
  have h := (innerSL ℂ b).intervalIntegral_comp_comm
    ((B.strong p a).intervalIntegrable (μ := volume) 0 B.T)
  change (∫ t in (0:ℝ)..B.T, ⟪b,B.W p t a⟫) = ⟪b,B.K p a⟫ at h
  rw [← h]
  simp only [W,ContinuousLinearMap.smul_apply,inner_smul_right]

def Inside {T : ℝ} (q : Gate T) (d : ℝ) : Prop :=
  ∀ t, t ∉ Set.Ioo 0 d → q.f t = 0

theorem short (a b : H) (h : ⟪b,B.V a⟫ ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ d < B.T ∧ ∀ q : Gate B.T, Inside q d → ⟪b,B.K q a⟫ ≠ 0 := by
  have hG (x : H) : (B.G 0).symm x = x := by
    apply (B.G 0).injective
    rw [LinearIsometryEquiv.apply_symm_apply,B.init]
  have h₀ : ⟪b,rotating B.G B.V 0 a⟫ ≠ 0 := by
    rw [rotating_apply,B.init,hG]
    exact h
  obtain ⟨d,hd,ht,hf⟩ := window B.positive (fun t => ⟪b,rotating B.G B.V t a⟫)
    (continuous_const.inner (rotating_strong B.G B.cont B.V a)) h₀
  refine ⟨d,hd,ht,fun q hq => ?_⟩
  rw [matrix_element]
  exact hf q.f q.cont q.pos hq q.on

omit [CompleteSpace H] in
theorem exists_gate {d : ℝ} (hd : 0 < d) (ht : d < B.T) :
    ∃ q : Gate B.T, Inside q d := by
  obtain ⟨f,hf,hp,ho,hn⟩ := profile hd
  exact ⟨⟨f,hf,hp,fun t h => ho t (fun h' => h ⟨h'.1,h'.2.trans ht⟩),hn⟩,ho⟩

#print axioms series
#print axioms derivative
#print axioms matrix_element
#print axioms short
#print axioms exists_gate
end Probe
end Detector.Pulse
