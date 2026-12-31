import FockSource
import ControlledFlow

/-! The physical spin-field Hilbert sum. The convention of FieldCuts.probe
is retained: false is the ground (-) component and true the excited (+)
component. Each component lies in the maximal free energy domain. -/
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
namespace Detector.Boson.Weyl
open Detector.Generator Detector.FieldCuts Detector.Autonomy Detector.General.Affine
variable {T : ℝ} (hT : 0 < T) (g : Coeff Shell.Labels)

/-- Graph of H_F + (μ + λ Z) Φ(g) + (ω/2 + u) Z on the Hilbert sum. -/
def spinSource (T : ℝ) (g : Coeff Shell.Labels) (ω l m u : ℝ) (x y : Joint F) : Prop :=
  source T g (m-l) (x false) (y false - ((-(ω/2+u):ℝ):ℂ) • x false) ∧
  source T g (m+l) (x true) (y true - ((ω/2+u:ℝ):ℂ) • x true)

def spinFlow (ω l m u t : ℝ) : Joint F ≃ₗᵢ[ℂ] Joint F :=
  controlled (flow hT g (m-l) (-(ω/2+u)) t) (flow hT g (m+l) (ω/2+u) t)

theorem spin_autonomous (ω l m u : ℝ) :
    Autonomous (spinSource T g ω l m u) (spinFlow hT g ω l m u) := by
  have hm := flow_spec hT g (m-l) (-(ω/2+u))
  have hp := flow_spec hT g (m+l) (ω/2+u)
  let M := flow hT g (m-l) (-(ω/2+u))
  let P := flow hT g (m+l) (ω/2+u)
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    change pair (M 0 (x false)) (P 0 (x true)) = x
    rw [hm.zero,hp.zero,pair_split]
  · intro t r x
    change pair (M (t+r) (x false)) (P (t+r) (x true)) =
      pair (M t (M r (x false))) (P t (P r (x true)))
    rw [hm.add,hp.add]
  · intro x
    exact (FieldCuts.join (F := F)).continuous.comp
      ((hm.strong (x false)).prodMk (hp.strong (x true)))
  · intro x y
    rw [spinSource,hm.generator,hp.generator]
    constructor
    · rintro ⟨h₁,h₂⟩
      have hd := ((FieldCuts.join (F := F)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
        0 (h₁.prodMk h₂)
      change HasDerivAt (fun t => spinFlow hT g ω l m u t x)
        (pair (-Complex.I • y false) (-Complex.I • y true)) 0 at hd
      rwa [← pair_scale,pair_split] at hd
    · intro hd
      exact ⟨((read (F := F) false).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd,
        ((read (F := F) true).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd⟩

include hT in
theorem spin_selfadjoint (ω l m u : ℝ) :
    AdjGraph (spinSource T g ω l m u) :=
  selfadjoint (spin_autonomous hT g ω l m u)

theorem spin_scalar_iff {ω : ℝ} {q : ℕ} (hw : ω*T = 2*Real.pi*q) (l m u : ℝ) :
    (∃ z : ℂ, ∀ x : Joint F, spinFlow hT g ω l m u T x = z • x) ↔
      ∃ n : ℤ, T*(u-2*S T g*m*l) = Real.pi*n := by
  rw [← longitudinal_iff hT g hw l m u]
  let M := flow hT g (m-l) (-(ω/2+u)) T
  let P := flow hT g (m+l) (ω/2+u) T
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z,fun x y => ?_⟩
    have he : pair (M y) (P x) = z • pair y x := hz (pair y x)
    rw [pair_scale,pair_equal] at he
    exact Prod.ext he.2 he.1
  · rintro ⟨z,hz⟩
    refine ⟨z,fun x => ?_⟩
    have he : (P (x true),M (x false)) = (z • x true,z • x false) :=
      hz (x true) (x false)
    rw [Prod.mk.injEq] at he
    change pair (M (x false)) (P (x true)) = z • x
    rw [he.1,he.2,← pair_scale,pair_split]

theorem spin_no_interior {ω : ℝ} {q : ℕ} (hw : ω*T = 2*Real.pi*q) :
    interior {p : ℝ × ℝ × ℝ | ∃ z : ℂ, ∀ x : Joint F,
      spinFlow hT g ω p.1 p.2.1 p.2.2 T x = z • x} = ∅ := by
  simp_rw [spin_scalar_iff hT g hw]
  exact Detector.General.Source.no_interior hT (S T g)

#print axioms spin_autonomous
#print axioms spin_selfadjoint
#print axioms spin_scalar_iff
#print axioms spin_no_interior
end Detector.Boson.Weyl
