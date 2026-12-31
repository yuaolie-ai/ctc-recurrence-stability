import PeriodGroups
import OrbitInputs
/-! The stabilizer of one event and the kernel of the action, including
their least positive generators. -/
open Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Periods
open Detector.Orbit Detector.Orbit.Seam Detector.Generator

namespace Geometry
variable {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Orbit.Flow M E)
def fixes (x : M) : AddSubgroup ℝ where
  carrier := {s | F.act s x = x}
  zero_mem' := F.zero x
  add_mem' := by
    intro t s ht hs
    change F.act (t+s) x = x
    rw [F.add,show F.act s x=x from hs]; exact ht
  neg_mem' := by
    intro t ht
    change F.act (-t) x = x
    calc
      _ = F.act (-t) (F.act t x) := congrArg (F.act (-t)) (Eq.symm ht)
      _ = x := by rw [← F.add,neg_add_cancel,F.zero]

def full : AddSubgroup ℝ where
  carrier := {s | ∀ x, F.act s x = x}
  zero_mem' := F.zero
  add_mem' := fun {_ _} ht hs x => (fixes F x).add_mem (ht x) (hs x)
  neg_mem' := fun {_} ht x => (fixes F x).neg_mem (ht x)

def cycle (p : ℝ) : Prop := 0<p ∧ ∀ x, F.act p x = x

theorem event_closed [T1Space M] (x : M) : IsClosed (fixes F x : Set ℝ) :=
  isClosed_singleton.preimage (F.time x)

theorem full_closed [T1Space M] : IsClosed (full F : Set ℝ) := by
  have he : (full F : Set ℝ) = ⋂ x, (fixes F x : Set ℝ) := by
    ext t; rw [Set.mem_iInter]; rfl
  rw [he]
  exact isClosed_iInter (event_closed F)

theorem least_global [T1Space M] {x : M} (hx : F.speed x ≠ 0)
    (hp : ∃ t, cycle F t) :
    ∃ P, IsLeast {t | cycle F t} P ∧ (∀ t, (∀ y, F.act t y = y) ↔ Multiple P t) := by
  obtain ⟨p,ht,he⟩ := hp
  rcases trichotomy (full F) (full_closed F) with h|h|⟨P,_,h,hl⟩
  · exact (ht.ne' ((h p).mp he)).elim
  · obtain ⟨δ,hδ,hu⟩ := F.positive_gap hx
    have hs := hu (δ/2) ⟨half_pos hδ,(show ∀ y, F.act (δ/2) y = y from h _) x⟩
    linarith
  · exact ⟨P,hl,h⟩

theorem periods [T1Space M] (g : M → MetricForm E) (hk : F.Killing g) (x : M)
    (ht : g x (F.speed x) (F.speed x) < 0) (hp : ∃ t, cycle F t) :
    ∃ (L P T : ℝ) (m : ℕ), 0 < m ∧
      IsLeast (F.returns x) L ∧ IsLeast {t | cycle F t} P ∧
      (∀ t, F.act t x = x ↔ Multiple L t) ∧
      (∀ t, (∀ y, F.act t y = y) ↔ Multiple P t) ∧
      P = (m:ℝ)*L ∧
      T = (∫ t in (0:ℝ)..L, F.lapse g (F.act t x)) ∧ T = L*F.lapse g x ∧
      IsLeast {τ | 0<τ ∧ F.act (τ/F.lapse g x) x = x} T ∧
      P*F.lapse g x = (m:ℝ)*T := by
  have hv : F.speed x ≠ 0 := by intro h; simp [h] at ht
  obtain ⟨P,hP,hg⟩ := least_global F hv hp
  obtain ⟨L,hL,hl,hi,_,hm⟩ :=
    F.clock hk ht (F.global_to_orbit P hP.1.1 hP.1.2 x)
  obtain ⟨m,hn,he⟩ := multiple_positive hL.1.1 hP.1.1 ((hl P).mp (hP.1.2 x))
  exact ⟨L,P,_,m,hn,hL,hP,hl,hg,he,hi.symm,rfl,hm,by rw [he,mul_assoc]⟩

theorem rescale_global {a P : ℝ} (ha : 0<a) (h : IsLeast {t | cycle F t} P) :
    IsLeast {t | cycle (F.rescale a) t} (P/a) := by
  refine ⟨⟨div_pos h.1.1 ha,?_⟩,?_⟩
  · intro x
    change F.act (a*(P/a)) x = _
    rw [mul_div_cancel₀ _ ha.ne']; exact h.1.2 x
  · rintro t ⟨ht,he⟩
    rw [div_le_iff₀ ha,mul_comm t a]
    exact h.2 ⟨mul_pos ha ht,he⟩

end Geometry
end Detector.Periods

#print axioms Detector.Periods.Geometry.event_closed
#print axioms Detector.Periods.Geometry.full_closed
#print axioms Detector.Periods.Geometry.least_global
#print axioms Detector.Periods.Geometry.periods
#print axioms Detector.Periods.Geometry.rescale_global
