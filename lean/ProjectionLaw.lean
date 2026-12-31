import ProjectionSetsFunctions
import ProjectionLawCountable

/-! Push a compact model forward along any real measurable energy map.
The result is a normalized projection-valued measure on the real line.
Sets outside the Borel σ-algebra are assigned zero. -/
open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Spectral
variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure PVM (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  proj : Set ℝ → H →L[ℂ] H
  univ : proj Set.univ = 1
  empty : proj ∅ = 0
  selfadjoint : ∀ s, MeasurableSet s → ContinuousLinearMap.adjoint (proj s) = proj s
  inter : ∀ s t, MeasurableSet s → MeasurableSet t → proj (s ∩ t) = proj s * proj t
  countable : ∀ s : ℕ → Set ℝ, (∀ i, MeasurableSet (s i)) →
    Pairwise (fun i j => Disjoint (s i) (s j)) →
      ∀ v, HasSum (fun i => proj (s i) v) (proj (⋃ i, s i) v)

theorem PVM.idempotent (P : PVM H) (s : Set ℝ) (hs : MeasurableSet s) :
    P.proj s * P.proj s = P.proj s := by
  rw [← P.inter _ _ hs hs,Set.inter_self]

theorem projection_law (M : Model X H) (e : X → ℝ) (hme : Measurable e) :
    ∃ P : PVM H, ∀ s : Set ℝ, MeasurableSet s →
      Rep M ((e ⁻¹' s).indicator (fun _ => (1:ℂ))) (P.proj s) := by
  classical
  let h := fun (s : Set ℝ) (hs : MeasurableSet s) =>
    indicator_rep M (e ⁻¹' s) (hme hs)
  let A : Set ℝ → H →L[ℂ] H := fun s =>
    if hs : MeasurableSet s then (h s hs).choose else 0
  have hr (s : Set ℝ) (hs : MeasurableSet s) :
      Rep M ((e ⁻¹' s).indicator (fun _ => (1:ℂ))) (A s) := by
    unfold A
    rw [dif_pos hs]
    exact (h s hs).choose_spec
  refine ⟨⟨A,?_,?_,fun s hs => (hr s hs).indicator_selfadjoint,?_,?_⟩,hr⟩
  · apply (hr _ MeasurableSet.univ).unique
    simpa only [Set.preimage_univ,Set.indicator_univ] using Rep.one M
  · apply (hr _ MeasurableSet.empty).unique
    simpa [Set.indicator] using Rep.zero M
  · intro s t hs ht
    apply (hr _ (hs.inter ht)).unique
    have he : (e ⁻¹' (s ∩ t)).indicator (fun _ => (1:ℂ)) =
        (fun z => (e ⁻¹' s).indicator (fun _ => (1:ℂ)) z *
          (e ⁻¹' t).indicator (fun _ => (1:ℂ)) z) := by
      funext z
      by_cases hu : e z ∈ s <;> by_cases hv : e z ∈ t <;> simp [Set.indicator,hu,hv]
    rw [he]
    exact (hr s hs).mul (hr t ht)
  · intro s hs hd v
    have hd' : Pairwise (fun i j => Disjoint (e ⁻¹' s i) (e ⁻¹' s j)) := by
      intro i j hij
      exact Set.disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp (hd hij) hi hj
    have hu := hr _ (MeasurableSet.iUnion hs)
    rw [Set.preimage_iUnion] at hu
    exact Rep.indicator_countable (s := fun i => e ⁻¹' s i)
      (A := fun i => A (s i)) hd' (fun i => hr _ (hs i)) hu v

#print axioms PVM.idempotent
#print axioms projection_law
end Detector.Spectral
