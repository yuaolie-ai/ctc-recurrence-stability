import NearReturn
import Echo
import ProgramRigidity
import CalibrationObstruction
import TimeWindow

/-! Conditional chronology exclusion with a single calibrated readout.
The calibration compares just one probability; the controller's outgoing
state and all correlations are unrestricted. No realizability postulate
is introduced as a logical primitive. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Autonomy
open Detector.Pulse Detector.Programming

variable {C H K : Type*}
  [NormedAddCommGroup C] [InnerProductSpace ℂ C]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The input embedding is held fixed. c labels the target pulse to
be imitated, not a parameter of the actual joint dynamics. M may be a
detector projection tensored with identities. -/
structure Experiment (C H K : Type*)
    [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  P : Processor C H K
  A : Flow K
  B : Probe H
  pulse : Gate B.T
  fixed : P.W = A.U B.T
  a : H
  b : H
  unit_a : ‖a‖ = 1
  unit_b : ‖b‖ = 1
  orth : ⟪b,a⟫ = 0
  M : K →L[ℂ] K
  dark : ∀ u, M (P.J u a) = 0
  contraction : ∀ x, ‖M x‖ ≤ ‖x‖
  allowed : ℝ → C → Prop

namespace Experiment
variable (E : Experiment C H K)

def signal (u : C) : ℝ := ‖E.M (E.P.W (E.P.J u E.a))‖^2
def ideal (c : ℝ) : ℝ := ‖⟪E.b,E.B.U E.pulse c E.a⟫‖^2
def slope : ℝ := ‖⟪E.b,E.B.K E.pulse E.a⟫‖ / 2

def Access : Prop :=
  ⟪E.b,E.B.K E.pulse E.a⟫ ≠ 0 ∧
  ∃ᶠ c in 𝓝[≠] (0:ℝ), ∃ u, E.allowed c u ∧ ‖u‖ = 1 ∧
    |E.ideal c - E.signal u| < (E.slope * |c|)^2

def Stable : Prop :=
  ∀ᶠ c in 𝓝[≠] (0:ℝ), ∀ u, E.allowed c u → ‖u‖ = 1 →
    Returns E.A E.B.T (E.P.J u E.a)

theorem dark_return {u : C} (h : Returns E.A E.B.T (E.P.J u E.a)) :
    E.signal u = 0 := by
  obtain ⟨z,hz⟩ := h
  simp [signal,E.fixed,hz,map_smul,E.dark]

theorem conflict (ha : E.Access) : ¬ E.Stable := by
  intro hs
  obtain ⟨hk,hacc⟩ := ha
  obtain ⟨c,⟨u,hu,hn,he⟩,hc,hr⟩ :=
    (hacc.and_eventually (hs.and (response E.B E.pulse E.orth hk))).exists
  rw [E.dark_return (hc u hu hn),sub_zero,ideal,abs_of_nonneg (sq_nonneg _)] at he
  exact not_lt_of_ge (pow_le_pow_left₀ (by positivity) hr 2) he

/-- CTC is a predicate on candidate orbits. Neither the geometry nor
the existence of a calibrated local device follows from this implication. -/
theorem no_ctc {L : Type*} (CTC : L → Prop)
    (available : L → Experiment C H K → Prop)
    (access : ∀ l, CTC l → ∃ e, available l e ∧ e.Access)
    (consistency : ∀ l, CTC l → ∀ e, available l e → e.Stable) :
    ¬ ∃ l, CTC l := by
  rintro ⟨l,h⟩
  obtain ⟨e,he,hA⟩ := access l h
  exact e.conflict hA (consistency l h e he)

#print axioms dark_return
#print axioms conflict
#print axioms no_ctc
end Experiment
end Detector.Autonomy
