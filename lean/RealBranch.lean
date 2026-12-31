import TwoLimits
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! Restrict the complex eigenbranch to a real coupling and normalize it. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Branch

theorem energy_regular {E : ℂ → ℂ} {s : ℝ} (he : HasDerivAt E (s:ℂ) 0) :
    HasDerivAt (fun c : ℝ => (E (c:ℂ)).re) s 0 := by
  have h : HasDerivAt E (s:ℂ) ((0:ℝ):ℂ) := by simpa using he
  exact h.real_of_complex

theorem energy_analytic {E : ℂ → ℂ} (he : AnalyticAt ℂ E 0) :
    AnalyticAt ℝ (fun c : ℝ => (E (c:ℂ)).re) 0 := by
  have h : AnalyticAt ℝ (fun c : ℝ => E (c:ℂ)) 0 :=
    he.restrictScalars.comp_of_eq (Complex.ofRealCLM.analyticAt 0) (by simp)
  exact (Complex.reCLM.analyticAt _).comp h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def unitRay (X : ℂ → H) (c : ℝ) := ((‖X (c:ℂ)‖ : ℂ)⁻¹) • X (c:ℂ)

theorem unitRay_zero {X : ℂ → H} (hn : ‖X 0‖ = 1) : unitRay X 0 = X 0 := by
  simp [unitRay,hn]

theorem unitRay_norm {X : ℂ → H} {c : ℝ} (hn : X (c:ℂ) ≠ 0) :
    ‖unitRay X c‖ = 1 := by
  rw [unitRay,norm_smul,norm_inv,Complex.norm_real,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

theorem eventually_unitRay_norm {X : ℂ → H} (ha : AnalyticAt ℂ X 0) (hn : ‖X 0‖ = 1) :
    ∀ᶠ c : ℝ in 𝓝 0, ‖unitRay X c‖ = 1 := by
  have hz : X 0 ≠ 0 := norm_ne_zero_iff.mp (by simp [hn])
  have h : Tendsto (fun c : ℝ => (c:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto (0:ℝ))
  filter_upwards [h.eventually (ha.continuousAt.eventually_ne hz)] with c hc
  exact unitRay_norm hc

variable [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]

theorem unitRay_regular {X : ℂ → H} (ha : AnalyticAt ℂ X 0) (hn : ‖X 0‖ = 1) :
    ∃ v : H, HasDerivAt (unitRay X) v 0 := by
  have h : AnalyticAt ℝ (fun c : ℝ => X (c:ℂ)) 0 :=
    ha.restrictScalars.comp_of_eq (Complex.ofRealCLM.analyticAt 0) (by simp)
  have hx : X ((0:ℝ):ℂ) ≠ 0 := norm_ne_zero_iff.mp (by simp [hn])
  have hd := h.differentiableAt
  have hn' := (hd.norm ℂ hx).hasDerivAt.ofReal_comp
  have hr := hn'.differentiableAt.inv (by simp [hn])
  exact ⟨_,(hr.smul hd).hasDerivAt⟩

#print axioms energy_regular
#print axioms energy_analytic
#print axioms unitRay_zero
#print axioms unitRay_norm
#print axioms eventually_unitRay_norm
#print axioms unitRay_regular
end Detector.Branch
