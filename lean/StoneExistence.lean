import StoneResolvent
import StoneApproximation
import StoneCompare
import StoneLimit
import BoundedFamily

/-! Stone's theorem for arbitrary (possibly unbounded) self-adjoint
operators, stated using graphs. The condition at zero excludes multivalued
relations. No unitary group is supplied as input. -/

open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 170000
namespace Detector.Stone
open Detector.Generator
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : H → H → Prop}

open Detector.General.Affine

theorem stone (hk : AdjGraph K) (hu : ∀ y, K 0 y → y = 0) :
    ∃! G, Autonomous K G := by
  have hd := graph_dense hk hu
  have hr (r : ℝ) (h : r ≠ 0) : Nonempty (Reg K r) := by
    obtain ⟨R,B,hg,he,hc⟩ := resolvent hk hu r h
    exact ⟨R,B,hg,he,hc⟩
  obtain ⟨A,hs,hc,ha⟩ := approximants hk hd hr
  obtain ⟨U,hU,ht⟩ := bounded_comparison A hs hc
  obtain ⟨G,hG⟩ := limit_group hk hd A ha U hU ht
  exact ⟨G,hG,fun _ h => unique_group h hG⟩

theorem stone_iff :
    (∃! G, Autonomous K G) ↔ (AdjGraph K ∧ ∀ y, K 0 y → y = 0) := by
  refine ⟨?_,fun h => stone h.1 h.2⟩
  rintro ⟨G,hG,_⟩
  refine ⟨selfadjoint hG,fun y hy => ?_⟩
  have h := (hG.generator _ _).mp hy
  simp only [map_zero] at h
  exact (smul_eq_zero.mp (h.unique (hasDerivAt_const (0:ℝ) (0:H)))).resolve_left
    (neg_ne_zero.mpr Complex.I_ne_zero)

/-- An operator on a possibly proper complex subspace. -/
theorem stone_operator (D : Submodule ℂ H) (A : D →ₗ[ℂ] H)
    (h : ∀ x y : H, (∃ v : D, ↑v = x ∧ A v = y) ↔
      ∀ v : D, ⟪x,A v⟫ = ⟪y,(v:H)⟫) :
    ∃! G, Autonomous (fun x y => ∃ v : D, ↑v = x ∧ A v = y) G := by
  apply stone
  · intro x y
    dsimp only
    rw [h x y]
    constructor
    · rintro hs _ _ ⟨v,rfl,rfl⟩
      exact hs v
    · intro hs v
      exact hs _ _ ⟨v,rfl,rfl⟩
  · rintro y ⟨v,hv,rfl⟩
    have he : v = 0 := Subtype.ext hv
    rw [he,map_zero]

theorem stone_perturb {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hk : AdjGraph K) (hu : ∀ y, K 0 y → y = 0)
    (J : P →L[ℝ] (H →L[ℂ] H)) (hs : ∀ p x y, ⟪x,J p y⟫ = ⟪J p x,y⟫) :
    ∃! G : P → ℝ → H ≃ₗᵢ[ℂ] H, ∀ p, Autonomous (fun x y => K x (y - J p x)) (G p) := by
  obtain ⟨U,hU,_⟩ := stone hk hu
  exact ⟨_,generates hU J hs,fun G hG => unique_dynamics hU J hs G hG⟩

#print axioms stone
#print axioms stone_iff
#print axioms stone_operator
#print axioms stone_perturb
end Detector.Stone
