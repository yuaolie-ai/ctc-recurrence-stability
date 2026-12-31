import MeasureModel

open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Spectral
variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Rep
variable {M : Model X H} {f g : X → ℂ} {A B : H →L[ℂ] H}


private theorem sub_cont (h : Rep M f A) (g : C(X,ℂ)) :
    Rep M (fun z => f z - g z) (A - M.ρ g) := by
  induction h with
  | cont f => simpa only [map_sub] using cont (M := M) (f - g)
  | lim F D h C hf₁ hf ha ih =>
    refine lim (fun n z => F n z - g z) (fun n => D n - M.ρ g) ih (C + ‖g‖)
      (fun n z => ?_) (fun z => (hf z).sub tendsto_const_nhds) (fun x => ?_)
    · exact (norm_sub_le _ _).trans (add_le_add (hf₁ n z) (g.norm_coe_le_norm z))
    · exact (ha x).sub tendsto_const_nhds

theorem sub (h : Rep M f A) (k : Rep M g B) :
    Rep M (fun z => f z - g z) (A - B) := by
  induction k with
  | cont g => exact h.sub_cont g
  | lim F D h' C h₁ hf ha ih =>
    obtain ⟨c,hb',hb⟩ := h.bound
    refine lim (fun n z => f z - F n z) (fun n => A - D n) ih (c + C)
      (fun n z => ?_) (fun z => tendsto_const_nhds.sub (hf z)) (fun x => ?_)
    · exact (norm_sub_le _ _).trans (add_le_add (hb z) (h₁ n z))
    · exact tendsto_const_nhds.sub (ha x)


private theorem mul_cont (h : Rep M f A) (g : C(X,ℂ)) :
    Rep M (fun z => f z * g z) (A * M.ρ g) := by
  induction h with
  | cont f => simpa only [map_mul] using cont (M := M) (f * g)
  | lim F D h C hf₁ hf ha ih =>
    refine lim (fun n z => F n z * g z) (fun n => D n * M.ρ g) ih (C * ‖g‖)
      (fun n z => ?_) (fun z => (hf z).mul tendsto_const_nhds) (fun x => ?_)
    · rw [norm_mul]; exact mul_le_mul (hf₁ n z) (g.norm_coe_le_norm z) (norm_nonneg _) ((norm_nonneg _).trans (hf₁ n z))
    · exact ha (M.ρ g x)

theorem mul (h : Rep M f A) (k : Rep M g B) :
    Rep M (fun z => f z * g z) (A * B) := by
  induction k with
  | cont g => exact h.mul_cont g
  | lim F D h' C h₁ hf ha ih =>
    obtain ⟨c,hb',hb⟩ := h.bound
    refine lim (fun n z => f z * F n z) (fun n => A * D n) ih (c * C)
      (fun n z => ?_) (fun z => tendsto_const_nhds.mul (hf z)) (fun x => ?_)
    · rw [norm_mul]; exact mul_le_mul (hb z) (h₁ n z) (norm_nonneg _) hb'
    · exact (A.continuous.tendsto _).comp (ha x)


private theorem add_cont (h : Rep M f A) (g : C(X,ℂ)) :
    Rep M (fun z => f z + g z) (A + M.ρ g) := by
  induction h with
  | cont f => simpa only [map_add] using cont (M := M) (f + g)
  | lim F D h C hf₁ hf ha ih =>
    refine lim (fun n z => F n z + g z) (fun n => D n + M.ρ g) ih (C + ‖g‖)
      (fun n z => ?_) (fun z => (hf z).add tendsto_const_nhds) (fun x => ?_)
    · exact (norm_add_le _ _).trans (add_le_add (hf₁ n z) (g.norm_coe_le_norm z))
    · exact (ha x).add tendsto_const_nhds

theorem add (h : Rep M f A) (k : Rep M g B) :
    Rep M (fun z => f z + g z) (A + B) := by
  induction k with
  | cont g => exact h.add_cont g
  | lim F D h' C h₁ hf ha ih =>
    obtain ⟨c,hb',hb⟩ := h.bound
    refine lim (fun n z => f z + F n z) (fun n => A + D n) ih (c + C)
      (fun n z => ?_) (fun z => tendsto_const_nhds.add (hf z)) (fun x => ?_)
    · exact (norm_add_le _ _).trans (add_le_add (hb z) (h₁ n z))
    · exact tendsto_const_nhds.add (ha x)

theorem scale (h : Rep M f A) (c : ℂ) :
    Rep M (fun z => c * f z) (c • A) := by
  induction h with
  | cont f => simpa only [map_smul] using cont (M := M) (c • f)
  | lim F D h C h₁ hf ha ih =>
    refine lim (fun n z => c * F n z) (fun n => c • D n) ih (‖c‖ * C)
      (fun n z => ?_) (fun z => (hf z).const_mul _) (fun x => (ha x).const_smul c)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h₁ n z) (norm_nonneg _)

#print axioms add
#print axioms sub
#print axioms mul
#print axioms scale
end Rep
end Detector.Spectral
