import CompactSpectrum
import StateCompact
import SingularRoot
import SingularPairing

/-! Spectral and trace-dual calculations on arbitrary complex Hilbert space. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι κ : Type*} {X : H →L[ℂ] H} {e : HilbertBasis ι ℂ H} {s : ι → ℝ}

def dualValues (b : HilbertBasis κ ℂ H) (X : H →L[ℂ] H) : Set ℝ :=
  {r : ℝ | ∃ A : H →L[ℂ] H, ‖A‖ ≤ 1 ∧ r = ‖∑' j, ⟪b j,A (X (b j))⟫‖}

/-- Singular values are counted with multiplicity, including zeros.
The use of a subset of H for indexing does not presume separability. -/
def HasSingularSum (X : H →L[ℂ] H) (r : ℝ) : Prop :=
  ∃ (S : Set H) (e : HilbertBasis S ℂ H) (s : S → ℝ), SingularSystem X e s ∧ HasSum s r

theorem singular_system [CompleteSpace H] (hc : SeqCompactOp X) :
    ∃ (S : Set H) (e : HilbertBasis S ℂ H) (s : S → ℝ), SingularSystem X e s := by
  let A := (ContinuousLinearMap.adjoint X).comp X
  have h₁ (x y : H) : ⟪A x,y⟫ = ⟪X x,X y⟫ :=
    ContinuousLinearMap.adjoint_inner_left X y (X x)
  have h₂ (x y : H) : ⟪x,A y⟫ = ⟪X x,X y⟫ :=
    ContinuousLinearMap.adjoint_inner_right X x (X y)
  have hpos (x : H) : 0 ≤ (⟪x,A x⟫).re := by
    rw [h₂]
    exact (sq_nonneg ‖X x‖).trans_eq (norm_sq_eq_re_inner (𝕜 := ℂ) (X x))
  obtain ⟨S,b,a,hp,he⟩ := positive_diagonal (hc.comp_left (ContinuousLinearMap.adjoint X))
    (fun x y => (h₁ x y).trans (h₂ x y).symm) hpos
  refine ⟨S,b,fun i => Real.sqrt (a i),fun _ => Real.sqrt_nonneg _,?_⟩
  intro i x
  rw [← h₁,show A (b i) = _ from he i,inner_smul_left,Complex.conj_ofReal,
    ← Complex.ofReal_pow,Real.sq_sqrt (hp i)]

namespace SingularSystem
variable (h : SingularSystem X e s)
include h

theorem partial_mem (b : HilbertBasis κ ℂ H) (F : Finset ι) :
    (∑ i ∈ F, s i) ∈ dualValues b X := by
  refine ⟨test X e s F,h.test_norm F,?_⟩
  rw [(h.finite_trace b F).tsum_eq,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun i _ => h.nonneg i)]

theorem summable_of_bounded (b : HilbertBasis κ ℂ H) (hb : BddAbove (dualValues b X)) :
    Summable s :=
  summable_of_sum_le h.nonneg (fun F => le_csSup hb (h.partial_mem b F))

theorem bounded (b : HilbertBasis κ ℂ H) (hs : Summable s) :
    BddAbove (dualValues b X) := by
  refine ⟨∑' i, s i,?_⟩
  rintro _ ⟨A,hA,rfl⟩
  exact h.bound b hs A hA

theorem dual_eq (b : HilbertBasis κ ℂ H) (hs : Summable s) :
    traceNorm b X = ∑' i, s i := by
  change sSup (dualValues b X) = _
  apply le_antisymm
  · refine csSup_le ⟨_,h.partial_mem b ∅⟩ ?_
    rintro _ ⟨A,hA,rfl⟩
    exact h.bound b hs A hA
  · exact le_of_tendsto hs.hasSum (Eventually.of_forall fun F =>
      le_csSup (h.bounded b hs) (h.partial_mem b F))

end SingularSystem

theorem HasSingularSum.dual {r : ℝ} (h : HasSingularSum X r) (b : HilbertBasis κ ℂ H) :
    traceNorm b X = r := by
  obtain ⟨_,_,_,he,hs⟩ := h
  exact (he.dual_eq b hs.summable).trans hs.tsum_eq

theorem HasSingularSum.trace [CompleteSpace H] {r : ℝ} (h : HasSingularSum X r)
    (b : HilbertBasis κ ℂ H) :
    ∃! R : H →L[ℂ] H, IsModulus X R ∧ HasSum (fun i => ⟪b i,R (b i)⟫) (r:ℂ) := by
  obtain ⟨_,_,_,he,hs⟩ := h
  obtain ⟨R,hR,hu⟩ := he.modulus hs.summable
  refine ⟨R,⟨hR,?_⟩,fun _ hh => hu _ hh.1⟩
  rw [← hs.tsum_eq]
  exact he.modulus_trace hs.summable hR b

#print axioms singular_system
#print axioms SingularSystem.partial_mem
#print axioms SingularSystem.summable_of_bounded
#print axioms SingularSystem.bounded
#print axioms SingularSystem.dual_eq
#print axioms HasSingularSum.dual
#print axioms HasSingularSum.trace
end Detector.Return
