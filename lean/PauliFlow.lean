import PauliExampleExpansion
import SpinTaylor
import AffineEvolutionDomain

/-! Instantiate the physical group in the two-qubit example. -/
noncomputable section
namespace Detector.Pauli
open Detector.Clifford Detector.Generator Detector.Tolerance Detector.Return Detector.General.Affine
open scoped ComplexInnerProductSpace
set_option maxHeartbeats 1700000

def vacuumFlow (_ : ℝ) := LinearIsometryEquiv.refl ℂ Two

theorem stationary : Autonomous (fun _ y => y = 0) vacuumFlow := by
  refine ⟨fun _ => rfl,fun _ _ _ => rfl,fun _ => continuous_const,fun x y => ?_⟩
  change y = 0 ↔ HasDerivAt (fun _ : ℝ => x) (-Complex.I • y) 0
  constructor
  · rintro rfl
    rw [smul_zero]
    exact hasDerivAt_const _ _
  · intro h
    have ht := h.unique (hasDerivAt_const (0:ℝ) x)
    exact (smul_eq_zero.mp ht).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)

def ham (T a b : ℝ) : Two →L[ℂ] Two := (Real.pi / T) • mixOp ZI XX a b

theorem ham_symm (T a b : ℝ) (x y : Two) : ⟪x,ham T a b y⟫ = ⟪ham T a b x,y⟫ := by
  simp only [ham,mixOp,← Complex.coe_smul,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply,inner_smul_left,inner_smul_right,inner_add_left,
    inner_add_right,Complex.conj_ofReal,pauli_pair.sa,pauli_pair.sb]

def flow (T a b : ℝ) := perturbed stationary (ham T a b) (ham_symm T a b)

theorem flow_graph (T a b : ℝ) :
    Autonomous (fun x y => y = (Real.pi / T) • mixOp ZI XX a b x) (flow T a b) := by
  simpa only [sub_eq_zero,ham,ContinuousLinearMap.smul_apply] using
    perturbed_autonomous stationary (ham T a b) (ham_symm T a b)

theorem orbit {T : ℝ} (ht : 0 < T) (a b : ℝ) :
    (∃ z : ℂ, ∀ v, flow T a b T v = z • v) ↔ ∃ n : ℕ, Real.sqrt (a^2+b^2) = n :=
  classification (flow_graph T a b) ht (fun _ => rfl)

theorem contrast {T u : ℝ} (ht : 0 < T) (hn : u ≠ 0) (hs : |u| < Real.sqrt 3) :
    (∀ v, flow T (Real.cos u) (Real.sin u) T v = -v) ∧
    0 < residual (flow T 1 u T) (rankOne input) ∧
    IsLeast (admissibleCosts input (flow T 1 u T) 0) (1/2) ∧
    ∀ ε : ℝ, 0 ≤ ε → IsLeast (admissibleCosts input (flow T 1 u T) ε)
      (price |Real.sin (Real.pi*Real.sqrt (1+u^2))| ε) :=
  ⟨rotating_path (u := u) (flow_graph T _ _) ht (fun _ => rfl),
    linear_path (flow_graph T _ _) ht (fun _ => rfl) hn hs⟩

#print axioms stationary
#print axioms ham_symm
#print axioms flow_graph
#print axioms orbit
#print axioms contrast
end Detector.Pauli
