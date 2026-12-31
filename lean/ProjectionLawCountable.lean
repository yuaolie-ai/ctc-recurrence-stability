import ProjectionLawAdjoint

/-! Strong countable additivity from bounded pointwise convergence of
finite disjoint sums. Using the full filter of finite subsets gives
unconditional HasSum, not just convergence in the initial order. -/
open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Spectral
variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Rep
variable {M : Model X H}

omit [BorelSpace X] in
theorem finset_sum {ι : Type*} (s : Finset ι) {f : ι → X → ℂ} {A : ι → H →L[ℂ] H}
    (h : ∀ i, Rep M (f i) (A i)) :
    Rep M (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using zero M
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem partial_indicators {s : ℕ → Set X}
    (hd : Pairwise (fun i j => Disjoint (s i) (s j))) (t : Finset ℕ) (x : X) :
    (∑ i ∈ t, (s i).indicator (fun _ => (1:ℂ)) x) =
      (⋃ i ∈ t, s i).indicator (fun _ => (1:ℂ)) x := by
  by_cases hx : x ∈ ⋃ i ∈ t, s i
  · obtain ⟨i,hi,hxi⟩ := Set.mem_iUnion₂.mp hx
    rw [Set.indicator_of_mem hx,Finset.sum_eq_single_of_mem i hi,
      Set.indicator_of_mem hxi]
    intro j _ hji
    have hj : x ∉ s j := Set.disjoint_left.mp (hd hji.symm) hxi
    simp [Set.indicator,hj]
  · simp only [Set.indicator,hx,if_false]
    apply Finset.sum_eq_zero
    intro i hi
    have hj : x ∉ s i := fun h => hx (Set.mem_iUnion₂.mpr ⟨i,hi,h⟩)
    simp [hj]

theorem indicator_countable {s : ℕ → Set X} {A : ℕ → H →L[ℂ] H}
    {B : H →L[ℂ] H} (hd : Pairwise (fun i j => Disjoint (s i) (s j)))
    (h : ∀ i, Rep M ((s i).indicator (fun _ => (1:ℂ))) (A i))
    (hu : Rep M ((⋃ i, s i).indicator (fun _ => (1:ℂ))) B) (v : H) :
    HasSum (fun i => A i v) (B v) := by
  let g := fun t : Finset ℕ => fun x => ∑ i ∈ t, (s i).indicator (fun _ => (1:ℂ)) x
  have hb (t : Finset ℕ) (x : X) : ‖g t x‖ ≤ 1 := by
    unfold g
    rw [partial_indicators hd]
    by_cases hx : x ∈ ⋃ i ∈ t, s i <;> simp [Set.indicator,hx]
  have ht (x : X) : Tendsto (fun t => g t x) atTop
      (𝓝 ((⋃ i, s i).indicator (fun _ => (1:ℂ)) x)) := by
    refine tendsto_const_nhds.congr' ?_
    by_cases hx : x ∈ ⋃ i, s i
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      filter_upwards [eventually_ge_atTop ({i} : Finset ℕ)] with t ht
      have he : x ∈ ⋃ i ∈ t, s i :=
        Set.mem_iUnion₂.mpr ⟨i,Finset.singleton_subset_iff.mp ht,hi⟩
      simp only [g,partial_indicators hd,Set.indicator_of_mem hx,Set.indicator_of_mem he]
    · refine Eventually.of_forall fun t => ?_
      have he : x ∉ ⋃ i ∈ t, s i := by
        intro hz
        obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp hz
        exact hx (Set.mem_iUnion.mpr ⟨i,hi⟩)
      dsimp only [g]
      rw [partial_indicators hd]
      simp only [Set.indicator,hx,he,if_false]
  have hl := pointwise_strong (g := g) (B := fun t => ∑ i ∈ t, A i)
    (fun t => finset_sum (f := fun i => (s i).indicator (fun _ => (1:ℂ))) t h)
    hu 1 hb ht v
  simpa only [ContinuousLinearMap.sum_apply] using hl

#print axioms finset_sum
#print axioms partial_indicators
#print axioms indicator_countable
end Rep
end Detector.Spectral
