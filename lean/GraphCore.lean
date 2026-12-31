import FockSource

/-! The occupation kets are a graph core of the maximal free generator.
Graph convergence there also controls the Segal field on its free domain. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
namespace Detector.Boson.Weyl

theorem ket_graph_dense {T : ℝ} (L : Submodule ℂ (F × F))
    (hc : IsClosed (L : Set (F × F)))
    (h : ∀ (a : Occ Shell.Labels) (z : F), K T (ket a) z → (ket a,z) ∈ L)
    {x y : F} (hy : K T x y) : (x,y) ∈ L := by
  classical
  have series (v : F) : HasSum (fun a => v a • ket a) v := by
    apply (lp.hasSum_single (by norm_num) v).congr_fun
    intro a
    apply lp.ext
    funext b
    change v a * ket a b = _
    by_cases ha : b = a
    · rw [ha,ket_self,mul_one,lp.single_apply_self]
    rw [ket_other ha,mul_zero,lp.single_apply_ne _ _ _ ha]
  have terms (a : Occ Shell.Labels) : (x a • ket a,y a • ket a) ∈ L := by
    have hh := L.smul_mem (x a) (h a _ (K_ket T a))
    change (x a • ket a,x a • (_ • ket a)) ∈ L at hh
    rw [smul_smul,mul_comm,← hy a] at hh
    exact hh
  have sums (s : Finset (Occ Shell.Labels)) :
      (∑ a ∈ s, x a • ket a, ∑ a ∈ s, y a • ket a) ∈ L := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty,Finset.sum_empty]
      exact L.zero_mem
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha,Finset.sum_insert ha]
      exact L.add_mem (terms a) ih
  apply hc.mem_of_tendsto ((series x).prodMk_nhds (series y))
  exact Eventually.of_forall sums

theorem field_graph_limit {T : ℝ} (hT : 0 < T) (g : Coeff Shell.Labels)
    {u v w : ℕ → F} {x y z : F}
    (hu : ∀ n, K T (u n) (v n)) (hw : ∀ n, generator g (u n) (w n))
    (hx : K T x y) (hz : generator g x z)
    (ha : Tendsto u atTop (𝓝 x)) (hb : Tendsto v atTop (𝓝 y)) :
    Tendsto w atTop (𝓝 z) := by
  obtain ⟨B,_,h⟩ := relative_field hT g 1 zero_lt_one
  have bound (n : ℕ) : ‖w n - z‖ ≤ 1 * ‖v n - y‖ + B * ‖u n - x‖ := by
    apply h
    · intro a
      change v n a - y a = _ * (u n a - x a)
      rw [hu n a,hx a,mul_sub]
    · unfold generator at *
      simpa only [map_sub,smul_sub] using (hw n).sub hz
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _) bound
  simpa only [mul_zero,add_zero] using
    ((tendsto_iff_norm_sub_tendsto_zero.mp hb).const_mul 1).add
      ((tendsto_iff_norm_sub_tendsto_zero.mp ha).const_mul B)

#print axioms ket_graph_dense
#print axioms field_graph_limit
end Detector.Boson.Weyl
