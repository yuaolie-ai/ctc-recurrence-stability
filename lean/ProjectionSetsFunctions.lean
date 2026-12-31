import ProjectionSets

/-! The same representation extends to simple functions and then all
bounded complex Borel functions, via norm-controlled approximation. -/
open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Spectral
variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem simple_rep (M : Model X H) (f : SimpleFunc X ℂ) :
    ∃ A, Rep M f A := by
  classical
  induction f using SimpleFunc.induction with
  | const c hs =>
    rename_i s
    obtain ⟨A,hA⟩ := indicator_rep M s hs
    refine ⟨c • A,?_⟩
    convert hA.scale c using 1
    funext z
    by_cases hz : z ∈ s <;> simp [SimpleFunc.piecewise,Set.indicator,hz]
  | add _ h₁ h₂ =>
    obtain ⟨A,hA⟩ := h₁
    obtain ⟨B,hB⟩ := h₂
    exact ⟨_,hA.add hB⟩

theorem bounded_borel_rep (M : Model X H) {f : X → ℂ} (hf : Measurable f)
    (C : ℝ) (hb : ∀ z, ‖f z‖ ≤ C) : ∃! A, Rep M f A := by
  let g := SimpleFunc.approxOn f hf Set.univ 0 (Set.mem_univ _)
  have hl (z : X) : Tendsto (fun n => g n z) atTop (𝓝 (f z)) :=
    SimpleFunc.tendsto_approxOn hf (Set.mem_univ 0) (subset_closure (Set.mem_univ _))
  have hu (n : ℕ) (z : X) : ‖g n z‖ ≤ C + C :=
    (SimpleFunc.norm_approxOn_zero_le hf (Set.mem_univ 0) z n).trans
      (add_le_add (hb z) (hb z))
  obtain ⟨A,hA⟩ := Rep.closed M (g := fun n => g n) (fun n => simple_rep M (g n))
    (C+C) hu hl
  exact ⟨A,hA,fun B hB => hB.unique hA⟩

#print axioms simple_rep
#print axioms bounded_borel_rep
end Detector.Spectral
