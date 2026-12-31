import OrbitReadout
import Mathlib.Topology.Algebra.Order.Archimedean

/-! Closed return subgroups for an arbitrary strongly continuous unitary
group and a Killing flow in centered coordinates. -/
open Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Periods
open Detector.Orbit Detector.Orbit.Seam Detector.Generator

def Multiple (p t : ℝ) := ∃ n : ℤ, t = (n:ℝ) * p

theorem multiple_positive {p t : ℝ} (hp : 0 < p) (ht : 0 < t) (h : Multiple p t) :
    ∃ n : ℕ, 0 < n ∧ t = (n:ℝ)*p := by
  obtain ⟨n,rfl⟩ := h
  have h1 : 0 < (n:ℝ) := pos_of_mul_pos_left ht hp.le
  have h2 : (0:ℤ) < n := by exact_mod_cast h1
  refine ⟨n.toNat,by omega,?_⟩
  rw [← Int.cast_natCast,Int.toNat_of_nonneg h2.le]

theorem least_multiple {p : ℝ} (hp : 0 < p) {P : ℝ → Prop}
    (h : ∀ s, P s ↔ Multiple p s) : IsLeast {s | 0 < s ∧ P s} p := by
  refine ⟨⟨hp,(h p).mpr ⟨1,by simp⟩⟩,?_⟩
  rintro t ⟨ht,hp'⟩
  obtain ⟨n,hn,rfl⟩ := multiple_positive hp ht ((h t).mp hp')
  exact le_mul_of_one_le_left hp.le (by exact_mod_cast (show 1 ≤ n from hn))

theorem trichotomy (A : AddSubgroup ℝ) (hc : IsClosed (A : Set ℝ)) :
    (∀ t, t ∈ A ↔ t = 0) ∨ (∀ t : ℝ, t ∈ A) ∨
    ∃ p : ℝ, 0 < p ∧ (∀ t, t ∈ A ↔ Multiple p t) ∧ IsLeast {t : ℝ | 0<t ∧ t ∈ A} p := by
  rcases A.dense_or_cyclic with hd|⟨a,he⟩
  · right; left
    intro t
    exact (show t ∈ (A : Set ℝ) from hc.closure_eq ▸ hd t)
  rw [← AddSubgroup.zmultiples_eq_closure] at he
  by_cases ha : a = 0
  · left
    intro t
    rw [he,ha,AddSubgroup.mem_zmultiples_iff]
    simp [eq_comm]
  have h : A = AddSubgroup.zmultiples |a| := by
    rcases le_total 0 a with h|h
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_nonpos h,AddSubgroup.zmultiples_neg]
  have hs : ∀ t, t ∈ A ↔ Multiple |a| t := by
    intro t
    rw [h,AddSubgroup.mem_zmultiples_iff]
    simp only [Multiple,zsmul_eq_mul,eq_comm]
  exact Or.inr (Or.inr ⟨_,abs_pos.mpr ha,hs,least_multiple (abs_pos.mpr ha) hs⟩)

section Unitary
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : H → H → Prop} {G : ℝ → H ≃ₗᵢ[ℂ] H}

def quantum (u : Autonomous D G) : AddSubgroup ℝ where
  carrier := {t | Scalar (G t)}
  zero_mem' := ⟨1,fun x => by rw [u.zero,one_smul]⟩
  add_mem' := by
    rintro s t ⟨z,hz⟩ ⟨w,hw⟩
    exact ⟨w*z,fun x => by rw [u.add,hw,map_smul,hz,smul_smul]⟩
  neg_mem' := by
    rintro t ⟨z,hz⟩
    by_cases he : z = 0
    · refine ⟨1,fun x => ?_⟩
      have hx : x = 0 := (G t).injective (by simp only [hz,he,zero_smul])
      simp [hx]
    · refine ⟨z⁻¹,fun x => ?_⟩
      apply (G t).injective
      rw [← u.add,add_neg_cancel,u.zero,map_smul,hz,inv_smul_smul₀ he]

theorem scalar_phase (a : H) (ha : ‖a‖ = 1) (U : H ≃ₗᵢ[ℂ] H) :
    Scalar U ↔ ∃ α : ℝ, ∀ x, U x = Complex.exp ((α:ℂ)*Complex.I) • x := by
  constructor
  · rintro ⟨z,hz⟩
    have hn := phase_modulus U a ha z (hz a)
    have he := Complex.norm_mul_exp_arg_mul_I z
    rw [hn,Complex.ofReal_one,one_mul] at he
    exact ⟨z.arg,fun x => by rw [he,hz]⟩
  · rintro ⟨α,h⟩
    exact ⟨_,h⟩

theorem quantum_closed (u : Autonomous D G) (a : H) (ha : ‖a‖ = 1) :
    IsClosed (quantum u : Set ℝ) :=
  Detector.General.AnalyticEndpoint.closed_all G u.strong ha

theorem quantum_cases (u : Autonomous D G) (a : H) (ha : ‖a‖ = 1) :
    (∀ t, Scalar (G t) ↔ t = 0) ∨ (∀ t, Scalar (G t)) ∨
    ∃ p : ℝ, 0 < p ∧ (∀ t, Scalar (G t) ↔ Multiple p t) ∧
      IsLeast {t : ℝ | 0 < t ∧ Scalar (G t)} p :=
  trichotomy (quantum u) (quantum_closed u a ha)

theorem no_least_for_all {P : ℝ → Prop} (h : ∀ t, P t) :
    ¬ ∃ p, IsLeast {s | 0 < s ∧ P s} p := by
  rintro ⟨p,hp⟩
  have hh := hp.2 (show p/2 ∈ {s | 0 < s ∧ P s} from ⟨half_pos hp.1.1,h _⟩)
  linarith [hp.1.1]

theorem no_least_for_zero {P : ℝ → Prop} (h : ∀ t, P t ↔ t = 0) :
    ¬ ∃ p, IsLeast {s | 0 < s ∧ P s} p := by
  rintro ⟨p,hp⟩
  exact hp.1.1.ne' ((h _).mp hp.1.2)

theorem grid_of_least (u : Autonomous D G) (a : H) (ha : ‖a‖ = 1)
    {p : ℝ} (hp : IsLeast {t | 0 < t ∧ Scalar (G t)} p) :
    ∀ t, Scalar (G t) ↔ Multiple p t := by
  rcases quantum_cases u a ha with h|h|⟨s,_,hs,hmin⟩
  · exact (no_least_for_zero h ⟨p,hp⟩).elim
  · exact (no_least_for_all h ⟨p,hp⟩).elim
  · rw [hp.unique hmin]; exact hs

theorem one_circuit (u : Autonomous D G) (a : H) (ha : ‖a‖ = 1)
    {p T : ℝ} (hp : IsLeast {t | 0 < t ∧ Scalar (G t)} p) (ht : 0<T) :
    Scalar (G T) ↔ ∃ n : ℕ, 0<n ∧ T=(n:ℝ)*p := by
  rw [grid_of_least u a ha hp T]
  refine ⟨multiple_positive hp.1.1 ht,?_⟩
  rintro ⟨n,_,h⟩
  exact ⟨n,by simpa using h⟩

theorem fixed_seam (U S : H ≃ₗᵢ[ℂ] H) (a : H) (ha : ‖a‖ = 1) :
    Scalar (U.trans S) ↔ ∃ α : ℝ, ∀ x, U x =
      Complex.exp ((α:ℂ)*Complex.I) • S.symm x := by
  rw [scalar_phase a ha]
  apply exists_congr
  intro α
  apply forall_congr'
  intro x
  constructor
  · intro h
    apply S.injective
    rw [map_smul,S.apply_symm_apply]
    exact h
  · intro h
    rw [LinearIsometryEquiv.trans_apply,h,map_smul,S.apply_symm_apply]
end Unitary
end Detector.Periods

#print axioms Detector.Periods.multiple_positive
#print axioms Detector.Periods.least_multiple
#print axioms Detector.Periods.trichotomy
#print axioms Detector.Periods.scalar_phase
#print axioms Detector.Periods.quantum_closed
#print axioms Detector.Periods.quantum_cases
#print axioms Detector.Periods.no_least_for_all
#print axioms Detector.Periods.no_least_for_zero
#print axioms Detector.Periods.grid_of_least
#print axioms Detector.Periods.one_circuit
#print axioms Detector.Periods.fixed_seam
