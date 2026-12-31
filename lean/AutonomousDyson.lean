import UnitaryGraph
import FlowCore
import PhysicalFlow
import AllAdjoint

/-! The autonomous generator is the physical Hamiltonian, with the
excited-vacuum energy added back. Its graph is independent of the dynamics. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Boson.Graph
open Detector.Generator Detector.Boson.Smear

def offset (T : ℝ) (q : ℕ) : ℂ := ((Real.pi*q/T : ℝ):ℂ)

def fullAction (d : Profile) (q : ℕ) (c : ℝ) : Joint F →L[ℂ] Joint F :=
  action q (step d) c (fieldOnGraph d q) + offset d.T q • graphJ q

def hamiltonian (d : Profile) (q : ℕ) (c : ℝ) (x y : Joint F) : Prop :=
  ∃ v, graphJ q v = x ∧ fullAction d q c v = y

theorem unshift (d : Profile) (q : ℕ) (c : ℝ) (x y : Joint F) :
    hamiltonian d q c x y ↔ coupled q (step d) c (fieldOnGraph d q) x
      (y - offset d.T q • x) := by
  constructor
  · rintro ⟨v,rfl,rfl⟩
    exact ⟨v,rfl,by simp [fullAction]⟩
  · rintro ⟨v,rfl,hv⟩
    exact ⟨v,rfl,by simp [fullAction,hv]⟩

theorem hamiltonian_domain (d : Profile) (q : ℕ) (c : ℝ) (x : Joint F) :
    (∃ y, hamiltonian d q c x y) ↔ ∃ y, Acts q x y := by
  constructor
  · rintro ⟨_,v,rfl,_⟩
    exact ⟨_,acts_graphJ q v⟩
  · rintro ⟨y,hy⟩
    exact ⟨_,_,hy.inverse,rfl⟩

theorem hamiltonian_dense (d : Profile) (q : ℕ) (c : ℝ) :
    Dense {x | ∃ y, hamiltonian d q c x y} := by
  apply (graphJ_dense q).mono
  rintro _ ⟨x,rfl⟩
  exact ⟨_,x,rfl,rfl⟩

theorem hamiltonian_adjoint (d : Profile) (q : ℕ) (ht : 0 < d.T) (c : ℝ) :
    AdjGraph (hamiltonian d q c) := by
  intro x y
  rw [unshift,model_selfadjoint_all d q ht c]
  constructor
  · intro h v z hv
    have he := h _ _ ((unshift d q c v z).mp hv)
    rw [inner_sub_right,inner_sub_left,inner_smul_right,inner_smul_left,offset,
      Complex.conj_ofReal] at he
    exact sub_left_inj.mp he
  · intro h v z hv
    have hm : hamiltonian d q c v (z + offset d.T q • v) :=
      (unshift d q c _ _).mpr (by simpa using hv)
    have he := h _ _ hm
    rw [inner_add_right,inner_smul_right] at he
    rw [inner_sub_left,inner_smul_left,← he,offset,Complex.conj_ofReal,add_sub_cancel_right]

variable {W U : ℝ → Joint F ≃ₗᵢ[ℂ] Joint F}

theorem dyson_generates (d : Profile) (q : ℕ) (ht : 0 < d.T) (c : ℝ)
    (hW : ∀ t, (d.field.particle c q).IsEvolution t (W t)) :
    Autonomous (hamiltonian d q c) (fullFlow d.T q W) := by
  refine of_core (graphJ q) (fullAction d q c) (graphJ_dense q)
    (d.field.particle c q).dense (hamiltonian_adjoint d q ht c) (fun _ _ => Iff.rfl)
    (fullFlow_zero d q c hW) (fullFlow_add d q c hW) ?_
  rintro v ⟨m,hv⟩
  exact fullFlow_deriv d.T q W (flow_zero d q c hW _)
    (flow_core d q c hW (m := m) hv)

theorem autonomous_eq_dyson (d : Profile) (q : ℕ) (ht : 0 < d.T) (c : ℝ)
    (hU : Autonomous (hamiltonian d q c) U)
    (hW : ∀ t, (d.field.particle c q).IsEvolution t (W t)) (t : ℝ) (x : Joint F) :
    U t x = freeJoint d.T q t (W t x) := by
  rw [hU.unique (hamiltonian_adjoint d q ht c) (hamiltonian_dense d q c)
    (dyson_generates d q ht c hW),fullFlow_apply]

theorem autonomous_exists (d : Profile) (q : ℕ) (ht : 0 < d.T) (c : ℝ) :
    ∃! U, Autonomous (hamiltonian d q c) U := by
  choose W hW using (d.field.particle c q).dyson_all
  have ha := dyson_generates d q ht c hW
  exact ⟨_,ha,fun _ h => h.unique (hamiltonian_adjoint d q ht c) (hamiltonian_dense d q c) ha⟩

def group (d : Profile) (q : ℕ) (ht : 0 < d.T) (c : ℝ) :=
  (autonomous_exists d q ht c).exists.choose

theorem group_spec (d : Profile) (q : ℕ) (ht : 0 < d.T) (c : ℝ) :
    Autonomous (hamiltonian d q c) (group d q ht c) :=
  (autonomous_exists d q ht c).exists.choose_spec

theorem free_group (d : Profile) (q : ℕ) (ht : 0 < d.T) (t : ℝ) (x : Joint F) :
    group d q ht 0 t x = freeJoint d.T q t x := by
  choose W hW using (d.field.particle 0 q).dyson_all
  have hz := Return.zero_dyson (d.field.particle 0 q) (by simp) (hW t) x
  rw [autonomous_eq_dyson d q ht 0 (group_spec d q ht 0) hW,hz]

/-- Equality for each real coupling and time, for all vectors.
Both groups are characterized by their generators. -/
theorem all_vectors (d : Profile) (q : ℕ) (ht : 0 < d.T) (c : ℝ)
    (t : ℝ) {V : Joint F ≃ₗᵢ[ℂ] Joint F}
    (hV : (d.field.particle c q).IsEvolution t V) (x : Joint F) :
    group d q ht c t x = group d q ht 0 t (V x) := by
  choose W hW using (d.field.particle c q).dyson_all
  have he := evolution_unique hV (hW t)
  rw [he,free_group,autonomous_eq_dyson d q ht c (group_spec d q ht c) hW]

theorem period_all (d : Profile) (q : ℕ) (ht : 0 < d.T) (c : ℝ)
    {V : Joint F ≃ₗᵢ[ℂ] Joint F} (hV : (d.field.particle c q).IsEvolution d.T V)
    (x : Joint F) : group d q ht c d.T x = (-1:ℂ)^q • V x := by
  rw [all_vectors d q ht c d.T hV,free_group,freeJoint_closes ht]

#print axioms hamiltonian_domain
#print axioms hamiltonian_dense
#print axioms hamiltonian_adjoint
#print axioms dyson_generates
#print axioms autonomous_eq_dyson
#print axioms autonomous_exists
#print axioms group_spec
#print axioms free_group
#print axioms all_vectors
#print axioms period_all
end Detector.Boson.Graph
