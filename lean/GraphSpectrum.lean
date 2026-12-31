import GraphLift
import GraphAxes
import GraphCompression
import GraphReality
import GraphDynamics

/-! Analytic eigenbranches of the concrete compact-time model.
The Hilbert space includes the full angular multiplicity of every shell.
E is the energy relative to the common free energy Ω/2. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Boson.Graph
open Detector.Branch Detector.Resonant

def step (d : Profile) : ℝ := 2 * Real.pi / d.T

theorem step_pos {d : Profile} (ht : 0 < d.T) : 0 < step d :=
  div_pos (mul_pos (by norm_num) Real.pi_pos) ht

/-- A is V J, a bounded operator on the graph-coordinate space.
The limit defining A is an operator-norm limit. -/
def fieldOnGraph (d : Profile) (q : ℕ) : Joint F →L[ℂ] Joint F :=
  (graph_field_norm d q (graphJ q) (graph_decay d q)).choose

theorem norm_convergence (d : Profile) (q : ℕ) :
    Tendsto (fun m => (Vcut d q m).comp (graphJ q)) atTop (𝓝 (fieldOnGraph d q)) :=
  (graph_field_norm d q (graphJ q) (graph_decay d q)).choose_spec

theorem convergence (d : Profile) (q : ℕ) (x : Joint F) :
    Tendsto (fun m => Vcut d q m (graphJ q x)) atTop (𝓝 (fieldOnGraph d q x)) :=
  ((ContinuousLinearMap.apply ℂ (Joint F) x : (Joint F →L[ℂ] Joint F) →L[ℂ] Joint F).continuous.tendsto _).comp (norm_convergence d q)

theorem pJ (q : ℕ) (v : Joint F) : shellP q (graphJ q v) = shellP q v := by
  simp [graphJ,shellP_idem,shellP_invD]

theorem Jp (q : ℕ) {v : Joint F} (hv : shellP q v = v) : graphJ q v = v := by
  have h := invD_shellP q v
  rw [hv] at h
  simp [graphJ,hv,h]

/-- In particular this is an analytic branch in the graph norm: the
parameter u itself is analytic and the state is J u. -/
structure EigenGerm (d : Profile) (q : ℕ) (x : Joint F) (s : ℝ)
    (u : ℂ → Joint F) (E : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ u 0
  start : graphJ q (u 0) = x
  vector : AnalyticAt ℂ (fun z => graphJ q (u z)) 0
  energy : AnalyticAt ℂ E 0
  base : E 0 = 0
  slope : HasDerivAt E (s:ℂ) 0
  eigen : ∀ᶠ z in 𝓝 (0:ℂ), graphJ q (u z) ≠ 0 ∧
    (step d:ℂ) • (u z - shellP q (u z)) + z • fieldOnGraph d q (u z) =
      E z • graphJ q (u z)

theorem germ_of_axis {d : Profile} {q : ℕ} {x y : Joint F} {s : ℝ} (ht : 0 < d.T)
    (h : Axis (shellP q) (fieldOnGraph d q) x y (s:ℂ)) :
    ∃ u E, EigenGerm d q x s u E := by
  have hn := Complex.ofReal_ne_zero.mpr (step_pos ht).ne'
  obtain ⟨u,E,hu,hu0,hE,hE0,hE',hv,hsol⟩ := h.lift (pJ q) (Jp q h.px) hn
  exact ⟨u,E,hu,by rw [hu0,Jp q h.px],hv,hE,hE0,hE',hsol⟩

theorem analytic_pair (d : Profile) (q : ℕ) (ht : 0 < d.T) (hq : 0 < q)
    (hw : 0 < d.weight q) :
    let α := (d.field.probe 0 q).e
    let r := Real.sqrt (d.weight q)
    ∃ β : Joint F, ‖β‖ = 1 ∧ ⟪α,β⟫ = 0 ∧
      (∃ u E, EigenGerm d q (plus α β) r u E) ∧
      (∃ u E, EigenGerm d q (minus α β) (-r) u E) := by
  obtain ⟨β,nb,hab,hpa,hpb,hc⟩ :=
    compression d q hq hw (fieldOnGraph d q) (convergence d q)
  obtain ⟨hp,hm⟩ := axes (shellP_idem q) hpa hpb (d.field.probe 0 q).en nb hab
    (Real.sqrt_pos.mpr hw) hc
  exact ⟨β,nb,hab,germ_of_axis ht hp,germ_of_axis ht hm⟩

theorem EigenGerm.phases {d : Profile} {q : ℕ} {x : Joint F} {s : ℝ}
    {u : ℂ → Joint F} {E : ℂ → ℂ} (h : EigenGerm d q x s u E)
    (ht : 0 < d.T) {W : ℝ → Joint F ≃ₗᵢ[ℂ] Joint F}
    (hW : ∀ c, (d.field.particle c q).IsEvolution d.T (W c)) :
    ∀ᶠ c : ℝ in 𝓝 (0:ℝ), graphJ q (u c) ≠ 0 ∧ ((E c).re : ℂ) = E c ∧
      W c (graphJ q (u c)) = Detector.Return.phase d.T (E c).re • graphJ q (u c) := by
  have htend : Tendsto (fun c : ℝ => (c:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto 0
  filter_upwards [htend.eventually h.eigen] with c hc
  obtain ⟨hn,he⟩ := hc
  have hr := energy_real d q (step d) c (E (c:ℂ)) (u c) _ hn (convergence d q _) he
  refine ⟨hn,hr,?_⟩
  have hp : Detector.Return.phase d.T (E c).re =
      Complex.exp (-Complex.I * (d.T:ℂ) * ((E c).re:ℂ)) := by
    unfold Detector.Return.phase
    push_cast
    congr 1
    ring
  rw [hp]
  apply endpoint d q ht c _ _ _ (convergence d q (u c)) _ (hW c)
  intro i a
  have ht' := congrArg (fun v : Joint F => v i a) he
  have ha := acts_graphJ q (u c) i a
  change (step d : ℂ) * ((u c - shellP q (u c)) i a) +
    (c:ℂ) * fieldOnGraph d q (u c) i a = E c * graphJ q (u c) i a at ht'
  rw [← ha,detune] at ht'
  rw [hr,mul_assoc]
  change (step d : ℂ) * (((Detector.Boson.energy a:ℂ) - if i then 0 else (q:ℂ)) *
    graphJ q (u c) i a) + _ = _
  cases i <;> simpa only [Bool.false_eq_true, if_false, if_true, Int.cast_sub,
    Int.cast_natCast,Int.cast_zero] using ht'

#print axioms norm_convergence
#print axioms convergence
#print axioms germ_of_axis
#print axioms analytic_pair
#print axioms EigenGerm.phases
end Detector.Boson.Graph
