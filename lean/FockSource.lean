import SourceClosure
import SourceGraphRelative
import WeylModesPacket

/-! The conditional phase criterion specialized to the actual oscillator
space, with no conjugation, spectral, or dynamics hypotheses. -/

open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
namespace Detector.Boson.Weyl
open Detector.Boson Detector.Shell

open Detector.General.Source Detector.General.Affine Detector.Generator
variable {T : ℝ} (hT : 0 < T) (g : Coeff Labels)

include hT in
theorem relative_field (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y w, K T x y → generator g x w →
      ‖w‖ ≤ ε*‖y‖ + B*‖x‖ := by
  obtain ⟨B,hB,h⟩ := relative_zero hT g ε he
  refine ⟨B,hB,fun x y w hy hw => ?_⟩
  obtain ⟨z,hz,ht⟩ := field_on_domain hT g hy
  have hh := field_unique hz hw
  subst z
  exact h x y w hy ht

theorem unique_flow (α e : ℝ) {U : ℝ → F ≃ₗᵢ[ℂ] F}
    (h : Autonomous (fun x y => source T g α x (y - (e:ℂ) • x)) U) :
    U = flow hT g α e := unique_group h (flow_spec hT g α e)

theorem sector_phase (α e : ℝ) (x : F) :
    flow hT g α e T x = Detector.Return.phase T (e - α^2*S T g) • x :=
  sector_endpoint (displacement (k hT g)) (free_autonomous T) (complete_square hT g)
    (fun x => free_period hT x) α e (flow_spec hT g α e) x

/-- Full two-sector recurrence. λ couples to Z, μ is the common source,
and 2u is the static change in the gap. -/
theorem longitudinal_iff {ω : ℝ} {q : ℕ} (hw : ω*T = 2*Real.pi*q) (l m u : ℝ) :
    Returns T (flow hT g (m+l) (ω/2+u)) (flow hT g (m-l) (-(ω/2+u))) ↔
      ∃ n : ℤ, T*(u-2*S T g*m*l) = Real.pi*n := by
  letI : Nontrivial F := ⟨⟨ket 0,0,by
    intro h
    have hn := ket_norm (ι := Labels) 0
    rw [h,norm_zero] at hn
    exact zero_ne_one hn⟩⟩
  apply return_iff (displacement (k hT g)) (free_autonomous T) (complete_square hT g)
    (fun x => free_period hT x) hw l m u
  · simpa only [one_mul] using flow_spec hT g (m+l) (ω/2+u)
  · simpa only [neg_one_mul,sub_eq_add_neg] using flow_spec hT g (m-l) (-(ω/2+u))

theorem compensate {ω : ℝ} {q : ℕ} (hw : ω*T = 2*Real.pi*q) (l m : ℝ) :
    let u := 2*S T g*m*l
    Returns T (flow hT g (m+l) (ω/2+u)) (flow hT g (m-l) (-(ω/2+u))) := by
  intro u
  exact (longitudinal_iff hT g hw l m u).mpr (compensated _ _ _ _)

theorem weak_axes {ω : ℝ} {q : ℕ} (hw : ω*T = 2*Real.pi*q) (hg : g ≠ 0)
    (l m : ℝ) (ha : |T*(2*S T g*m*l)| < Real.pi) :
    Returns T (flow hT g (m+l) (ω/2)) (flow hT g (m-l) (-(ω/2))) ↔
      m = 0 ∨ l = 0 := by
  simpa only [add_zero] using
    (longitudinal_iff hT g hw l m 0).trans (axes hT (S_pos hT hg) ha)

open Smear
theorem smear_iff {a : ℝ} (f : Smear a) {q : ℕ} (hq : 0 < q) (ha : 0 < a)
    (haq : a < T/(4*q)) {ω : ℝ} (hw : ω*T = 2*Real.pi*q) (l m u : ℝ) :
    let b := Shell.basis.repr ((f.modes hT referenceAxis_unit).packet 0)
    0 < S T b ∧
    (Returns T (flow hT b (m+l) (ω/2+u)) (flow hT b (m-l) (-(ω/2+u))) ↔
      ∃ n : ℤ, T*(u-2*S T b*m*l) = Real.pi*n) :=
  ⟨smear_positive hT f referenceAxis_unit hq ha haq 0, longitudinal_iff hT _ hw l m u⟩

#print axioms relative_field
#print axioms unique_flow
#print axioms sector_phase
#print axioms longitudinal_iff
#print axioms compensate
#print axioms weak_axes
#print axioms smear_iff
end Detector.Boson.Weyl
