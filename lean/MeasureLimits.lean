import MeasureStrong

open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Spectral
variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Rep
variable {M : Model X H} {f g : X → ℂ} {A B : H →L[ℂ] H}


theorem closed (M : Model X H) {g : ℕ → X → ℂ} {f : X → ℂ}
    (h : ∀ n, ∃ A, Rep M (g n) A) (C : ℝ) (hb : ∀ n z, ‖g n z‖ ≤ C)
    (hf : ∀ z, Tendsto (fun n => g n z) atTop (𝓝 (f z))) : ∃ A, Rep M f A := by
  choose L hL using h
  have hc (x : H) : CauchySeq (fun n => L n x) := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    simp_rw [dist_eq_norm]
    apply strong_zero (M := M) (F := fun n : ℕ × ℕ => fun z => g n.1 z - g n.2 z)
      (L := fun n => L n.1 - L n.2) (fun n => (hL _).sub (hL _)) x (C+C)
    · exact Eventually.of_forall fun n => Eventually.of_forall fun z =>
        (norm_sub_le _ _).trans (add_le_add (hb _ _) (hb _ _))
    · refine Eventually.of_forall fun z => ?_
      have h₁ : Tendsto (fun n : ℕ × ℕ => g n.1 z) atTop (𝓝 (f z)) :=
        (hf z).comp (show Tendsto Prod.fst (atTop : Filter (ℕ × ℕ)) atTop by rw [← prod_atTop_atTop_eq]; exact tendsto_fst)
      have h₂ : Tendsto (fun n : ℕ × ℕ => g n.2 z) atTop (𝓝 (f z)) :=
        (hf z).comp (show Tendsto Prod.snd (atTop : Filter (ℕ × ℕ)) atTop by rw [← prod_atTop_atTop_eq]; exact tendsto_snd)
      simpa only [sub_self] using h₁.sub h₂
  choose u hu using fun x => cauchySeq_tendsto_of_complete (hc x)
  let T : H →ₗ[ℂ] H :=
    { toFun := u
      map_add' := fun x y =>
        tendsto_nhds_unique (hu (x+y)) (((hu x).add (hu y)).congr (fun n => (map_add _ x y).symm))
      map_smul' := fun c x =>
        tendsto_nhds_unique (hu (c • x)) (((hu x).const_smul c).congr (fun n => (map_smul _ c x).symm)) }
  have ht (x : H) : ‖T x‖ ≤ |C| * ‖x‖ :=
    le_of_tendsto (hu x).norm (Eventually.of_forall fun n =>
      (hL n).op_bound _ (abs_nonneg _) (fun z => (hb n z).trans (le_abs_self C)) x)
  exact ⟨T.mkContinuous _ ht,lim g L hL C hb hf hu⟩

#print axioms closed
end Rep
end Detector.Spectral
