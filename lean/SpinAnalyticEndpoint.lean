import SpinSource
import ReturnNull
import LatticeTheorem

/-! The two phase functions assemble into analytic vector orbits on the
full spin–field space. This checks the endpoint regularity for the
concrete unbounded longitudinal coupling, at the specified period. -/

open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000
namespace Detector.Boson.Weyl
open Detector.FieldCuts Detector.Autonomy Detector.General.Source
open Detector.General.AnalyticEndpoint Detector.Spectral
variable {T : ℝ} (hT : 0 < T) (g : Coeff Shell.Labels)

def spinEnd (ω : ℝ) (p : ℝ × ℝ × ℝ) : Joint F ≃ₗᵢ[ℂ] Joint F :=
  spinFlow hT g ω p.1 p.2.1 p.2.2 T

theorem spin_formula (ω : ℝ) (p : ℝ × ℝ × ℝ) (x : Joint F) :
    spinEnd hT g ω p x =
      pair (Detector.Return.phase T (branch ω (S T g) p.1 p.2.1 p.2.2 (-1)) • x false)
           (Detector.Return.phase T (branch ω (S T g) p.1 p.2.1 p.2.2 1) • x true) := by
  change pair (flow hT g (p.2.1-p.1) (-(ω/2+p.2.2)) T (x false))
    (flow hT g (p.2.1+p.1) (ω/2+p.2.2) T (x true)) = _
  rw [sector_phase,sector_phase]
  simp [branch,sub_eq_add_neg]

theorem spin_analytic (ω : ℝ) (x : Joint F) (p : ℝ × ℝ × ℝ) :
    AnalyticAt ℝ (fun a => spinEnd hT g ω a x) p := by
  simp_rw [spin_formula]
  have hm := (analytic_phase T ω (S T g) (-1) p (Set.mem_univ _)).fun_smul
    (analyticAt_const (v := x false))
  have hp := (analytic_phase T ω (S T g) 1 p (Set.mem_univ _)).fun_smul
    (analyticAt_const (v := x true))
  exact (((FieldCuts.join (F := F)).restrictScalars ℝ).analyticAt _).comp (hm.prod hp)

theorem spin_cont (ω : ℝ) (x : Joint F) : Continuous (fun a => spinEnd hT g ω a x) :=
  continuous_iff_continuousAt.mpr fun p => (spin_analytic hT g ω x p).continuousAt

theorem spin_line (ω : ℝ) (a b : Joint F) (p v : ℝ × ℝ × ℝ) :
    AnalyticOnNhd ℝ (fun t : ℝ => ⟪b,spinEnd hT g ω (p + t • v) a⟫) Set.univ := by
  intro t _
  have hl : AnalyticAt ℝ (fun u : ℝ => p + u • v) t :=
    analyticAt_const.add (analyticAt_id.fun_smul analyticAt_const)
  have ha := (spin_analytic hT g ω a _).comp hl
  exact (((innerSL ℂ b).restrictScalars ℝ).analyticAt _).comp ha

include hT in
theorem spin_lattice {ω : ℝ} {q : ℕ} (hw : ω*T = 2*Real.pi*q) (l m u : ℝ) :
    (∃ θ, spec (spinSource T g ω l m u) ⊆ grid T θ) ↔
      ∃ n : ℤ, T*(u-2*S T g*m*l) = Real.pi*n := by
  rw [← scalar_iff_grid (spin_autonomous hT g ω l m u) hT]
  exact spin_scalar_iff hT g hw l m u

theorem spin_witness {ω : ℝ} {q : ℕ} (hw : ω*T = 2*Real.pi*q) :
    ∃ w, ¬AllReturns (spinEnd hT g ω) w := by
  by_contra! h
  have he : interior {p | AllReturns (spinEnd hT g ω) p} = ∅ := spin_no_interior hT g hw
  simp [h] at he

theorem spin_generic {ω : ℝ} {q : ℕ} (hw : ω*T = 2*Real.pi*q) :
    IsClosed {p | AllReturns (spinEnd hT g ω) p} ∧
    interior {p | AllReturns (spinEnd hT g ω) p} = ∅ ∧
    ∃ a : Joint F, ‖a‖ = 1 ∧ IsOpen {p | ¬RayReturns (spinEnd hT g ω) a p} ∧
      Dense {p | ¬RayReturns (spinEnd hT g ω) a p} := by
  obtain ⟨w,hn⟩ := spin_witness hT g hw
  exact (dichotomy _ (spin_cont hT g ω) (spin_line hT g ω)).resolve_left (fun h => hn (h w))

theorem spin_null {ω : ℝ} {q : ℕ} (hw : ω*T = 2*Real.pi*q)
    (μ : Measure (ℝ × ℝ × ℝ)) [μ.IsAddHaarMeasure] [SFinite μ] :
    μ {p | AllReturns (spinEnd hT g ω) p} = 0 ∧
    ∃ a : Joint F, ‖a‖ = 1 ∧ μ {p | RayReturns (spinEnd hT g ω) a p} = 0 := by
  obtain ⟨w,hn⟩ := spin_witness hT g hw
  exact null_returns μ _ (spin_cont hT g ω) (spin_line hT g ω) hn

#print axioms spin_witness
#print axioms spin_generic
#print axioms spin_null
#print axioms spin_formula
#print axioms spin_analytic
#print axioms spin_cont
#print axioms spin_line
#print axioms spin_lattice
end Detector.Boson.Weyl
