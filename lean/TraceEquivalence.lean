import SingularSum
import FiniteDual

/-! Equivalence of the trace class and of three trace-norm calculations.
All series appearing in a finite dual class are proved summable. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {κ : Type*} {X : H →L[ℂ] H}

def singularNorm (X : H →L[ℂ] H) := sSup {r : ℝ | HasSingularSum X r}

def TraceClass (X : H →L[ℂ] H) : Prop := ∃ r, HasSingularSum X r

variable [CompleteSpace H]

theorem singular_unique {r t : ℝ} (hr : HasSingularSum X r) (ht : HasSingularSum X t) : r = t := by
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℂ H
  exact (hr.dual b).symm.trans (ht.dual b)

theorem singularNorm_eq {r : ℝ} (hr : HasSingularSum X r) : singularNorm X = r := by
  have hset : {t : ℝ | HasSingularSum X t} = {r} := by
    ext t
    exact ⟨fun ht => singular_unique ht hr,fun he => (show t = r from he).symm ▸ hr⟩
  rw [singularNorm,hset,csSup_singleton]

/-- No prior assumption that the traces of arbitrary products converge is
needed in the reverse direction. Finite-rank witnesses already suffice. -/
theorem trace_class_iff (b : HilbertBasis κ ℂ H) (X : H →L[ℂ] H) :
    TraceClass X ↔ BddAbove (dualValues b X) := by
  constructor
  · rintro ⟨_,_,_,_,he,hs⟩
    exact he.bounded b hs.summable
  · intro hb
    obtain ⟨S,e,s,h⟩ := singular_system (bounded_dual_compact b X hb)
    exact ⟨_,S,e,s,h,(h.summable_of_bounded b hb).hasSum⟩

theorem trace_duality (b : HilbertBasis κ ℂ H) (h : TraceClass X) :
    (∀ A : H →L[ℂ] H, ‖A‖ ≤ 1 → Summable (fun i => ⟪b i,A (X (b i))⟫)) ∧
    HasSingularSum X (traceNorm b X) ∧ traceNorm b X = singularNorm X ∧
    (∃! R : H →L[ℂ] H, IsModulus X R ∧
      HasSum (fun i => ⟪b i,R (b i)⟫) (traceNorm b X:ℂ)) := by
  obtain ⟨r,hr⟩ := h
  rw [hr.dual b,singularNorm_eq hr]
  refine ⟨?_,hr,rfl,hr.trace b⟩
  obtain ⟨_,_,_,he,hs⟩ := hr
  exact fun A hA => (he.pairing b hs.summable A hA).summable

omit [CompleteSpace H] in
theorem trace_independent {ι : Type*} (a : HilbertBasis ι ℂ H) (b : HilbertBasis κ ℂ H)
    (h : TraceClass X) : traceNorm a X = traceNorm b X := by
  obtain ⟨_,hr⟩ := h
  exact (hr.dual a).trans (hr.dual b).symm

theorem density_difference {ψ : H} (hψ : ‖ψ‖ = 1) {σ : H →L[ℂ] H}
    (hσ : NormalState σ) : TraceClass (rankOne ψ - σ) := by
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℂ H
  apply (trace_class_iff b _).mpr
  obtain ⟨_,ι,_,p,e,hp,hs,he,hv⟩ := hσ
  refine ⟨2 * distance ψ σ,?_⟩
  rintro _ ⟨A,hA,rfl⟩
  rw [(trace_series b hp hs he hv ψ A hA).tsum_eq]
  exact dual_upper hψ hp hs he hv _ ⟨A,hA,rfl⟩

theorem singular_distance {ψ : H} (hψ : ‖ψ‖ = 1) {σ : H →L[ℂ] H}
    (hσ : NormalState σ) : singularNorm (rankOne ψ - σ) = 2 * distance ψ σ := by
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℂ H
  rw [← (trace_duality b (density_difference hψ hσ)).2.2.1,trace_norm_eq b hψ hσ]

theorem modulus_iff (X R : H →L[ℂ] H) :
    IsModulus X R ↔ (∀ x y, ⟪R x,y⟫ = ⟪x,R y⟫) ∧
      (∀ x, 0 ≤ (⟪x,R x⟫).re) ∧ R.comp R = (ContinuousLinearMap.adjoint X).comp X := by
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨h₁,h₂,?_⟩
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro v
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right,← h₁,h₃]
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨h₁,h₂,?_⟩
    intro v x
    have he : R (R x) = ContinuousLinearMap.adjoint X (X x) :=
      DFunLike.congr_fun h₃ x
    rw [h₁,he,ContinuousLinearMap.adjoint_inner_right]

#print axioms modulus_iff
#print axioms singular_unique
#print axioms singularNorm_eq
#print axioms trace_class_iff
#print axioms trace_duality
#print axioms trace_independent
#print axioms density_difference
#print axioms singular_distance
end Detector.Return
