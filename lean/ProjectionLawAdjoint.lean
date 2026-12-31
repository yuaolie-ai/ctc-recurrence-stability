import ProjectionSets

/-! The representation respects conjugation. The weak limit of the
adjoints identifies the adjoint of the strong limit; bounded scalar
convergence supplies strong convergence of the candidate adjoints. -/
open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Spectral
variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Rep
open ContinuousLinearMap (adjoint)
variable {M : Model X H} {f : X → ℂ} {A : H →L[ℂ] H}

theorem pointwise_strong {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {g : ι → X → ℂ} {B : ι → H →L[ℂ] H} (h : ∀ n, Rep M (g n) (B n))
    (k : Rep M f A) (C : ℝ) (hb : ∀ n z, ‖g n z‖ ≤ C)
    (hf : ∀ z, Tendsto (fun n => g n z) l (𝓝 (f z))) (x : H) :
    Tendsto (fun n => B n x) l (𝓝 (A x)) := by
  obtain ⟨D,_,hD⟩ := k.bound
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine strong_zero (l := l) (F := fun n z => g n z - f z) (L := fun n => B n - A)
    (fun n => (h n).sub k) x (C+D)
    (Eventually.of_forall fun n => Eventually.of_forall fun z =>
      (norm_sub_le _ _).trans (add_le_add (hb n z) (hD z)))
    (Eventually.of_forall fun z => ?_)
  simpa only [sub_self] using (hf z).sub (tendsto_const_nhds (x := f z))

theorem conjugate (h : Rep M f A) :
    Rep M (fun z => conj (f z)) (adjoint A) := by
  induction h with
  | cont f =>
    have hh := cont (M := M) (star f)
    rw [map_star,ContinuousLinearMap.star_eq_adjoint] at hh
    exact hh
  | @lim f A g B h C hb hf ha ih =>
    have hd (n : ℕ) (z : X) : ‖conj (g n z)‖ ≤ C := by
      rw [Complex.norm_conj]
      exact hb _ _
    have ht (z : X) : Tendsto (fun n => conj (g n z)) atTop (𝓝 (conj (f z))) :=
      (Complex.continuous_conj.tendsto _).comp (hf z)
    obtain ⟨D,hD⟩ := closed M (g := fun n z => conj (g n z))
      (f := fun z => conj (f z)) (fun n => ⟨_,ih n⟩) C hd ht
    have he : D = adjoint A := by
      apply ContinuousLinearMap.ext
      intro x
      apply ext_inner_right ℂ
      intro y
      rw [ContinuousLinearMap.adjoint_inner_left]
      have hu := pointwise_strong (g := fun n z => conj (g n z))
        (B := fun n => adjoint (B n)) ih hD C hd ht x
      have hleft : Tendsto (fun n => ⟪adjoint (B n) x,y⟫) atTop (𝓝 ⟪D x,y⟫) :=
        hu.inner tendsto_const_nhds
      have hright : Tendsto (fun n => ⟪x,B n y⟫) atTop (𝓝 ⟪x,A y⟫) :=
        tendsto_const_nhds.inner (ha y)
      simp only [ContinuousLinearMap.adjoint_inner_left] at hleft
      exact tendsto_nhds_unique hleft hright
    rw [← he]
    exact hD

theorem indicator_selfadjoint {s : Set X}
    (h : Rep M (s.indicator (fun _ => (1:ℂ))) A) : adjoint A = A := by
  have hh := h.conjugate
  have he : (fun z => conj (s.indicator (fun _ => (1:ℂ)) z)) =
      s.indicator (fun _ => (1:ℂ)) := by
    funext z
    by_cases hz : z ∈ s <;> simp [Set.indicator,hz]
  rw [he] at hh
  exact hh.unique h

#print axioms pointwise_strong
#print axioms conjugate
#print axioms indicator_selfadjoint
end Rep
end Detector.Spectral
