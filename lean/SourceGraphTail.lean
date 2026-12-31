import SourceGraph
import SegalExpData
import FreeGraph

/-! Cutoff removal for arbitrary square-summable field profiles. The free
generator controls the high particle-number tail, even with infinitely
many angular modes. A geometric subsequence suffices at square-root growth. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
namespace Detector.Boson.Weyl
open Detector.Generator Detector.Boson.Graph
variable {T : ℝ} {x y : F}

theorem P_limit (x : F) : Tendsto (fun n => P n x) atTop (𝓝 x) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨z,⟨N,hz⟩,hd⟩ := Metric.mem_closure_iff.mp (p_dense x) (ε/2) (half_pos hε)
  refine ⟨N,fun n hn => ?_⟩
  have hp : P n z = z := by rw [← hz,p_nested,min_eq_right hn]
  have hc : dist (P n x) z ≤ dist x z := by
    conv_lhs => rhs; rw [← hp]
    rw [dist_eq_norm,← map_sub,dist_eq_norm]
    exact p_contract _ _
  change dist (P n x) x < ε
  apply lt_of_le_of_lt (dist_triangle _ z _)
  rw [dist_comm z x]
  linarith

theorem fock_domination {x y : F} (h : ∀ a, ‖x a‖ ≤ ‖y a‖) : ‖x‖ ≤ ‖y‖ := by
  apply lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _)
  intro s
  refine le_trans (Finset.sum_le_sum ?_) (lp.sum_rpow_le_norm_rpow (by norm_num) y s)
  intro a _
  exact Real.rpow_le_rpow (norm_nonneg _) (h a) ENNReal.toReal_nonneg

theorem tail (hT : 0 < T) (h : K T x y) (m : ℕ) :
    ‖x - P m x‖ ≤ T / (2 * Real.pi) / ((m:ℝ)+1) * ‖y‖ := by
  let c := T / (2 * Real.pi) / ((m:ℝ)+1)
  have hc : 0 ≤ c := by unfold c; positivity
  have he : ‖(c:ℂ) • y‖ = c * ‖y‖ := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
  change _ ≤ c * ‖y‖
  rw [← he]
  apply fock_domination
  intro a
  change ‖x a - P m x a‖ ≤ ‖(c:ℂ) * y a‖
  rw [p_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
  by_cases hm : number a ≤ m
  · rw [if_pos hm,sub_self,norm_zero]
    exact mul_nonneg hc (norm_nonneg _)
  rw [if_neg hm,sub_zero,h a,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (energy a:ℝ) / T),← mul_assoc]
  apply le_mul_of_one_le_left (norm_nonneg _)
  have hn : (m:ℝ)+1 ≤ (energy a : ℝ) := by
    have hh : m+1 ≤ energy a := (Nat.lt_of_not_le hm).trans_le (number_le_energy a)
    exact_mod_cast hh
  unfold c
  rw [show T / (2*Real.pi) / ((m:ℝ)+1) * (2 * Real.pi * (energy a:ℝ) / T) =
    (energy a:ℝ)/((m:ℝ)+1) by field_simp; ring]
  exact (one_le_div (by positivity)).mpr hn

theorem step_tail (hT : 0 < T) (h : K T x y) (g : Coeff Shell.Labels)
    {m n : ℕ} (hm : n ≤ m) :
    dist (segal g (P n x)) (segal g (P m x)) ≤
      2 * ‖g‖ * Real.sqrt ((m:ℝ)+1) * (T/(2*Real.pi)/((n:ℝ)+1)*‖y‖) := by
  have hp : P m (P n x) = P n x := by rw [p_nested,min_eq_right hm]
  have hq : P m (P m x) = P m x := by rw [p_nested,min_self]
  have hc : ‖P m x - P n x‖ ≤ ‖x - P n x‖ := by
    simpa only [map_sub,hp] using p_contract m (x - P n x)
  rw [dist_comm,dist_eq_norm,segal_core g hq,segal_core g hp,← map_sub]
  refine ((segalCut (m+1) g).le_opNorm _).trans ?_
  rw [← Nat.cast_succ]
  exact mul_le_mul (segalCut_bound g (m+1)) (hc.trans (tail hT h n))
    (norm_nonneg _) (by positivity)

#print axioms P_limit
#print axioms fock_domination
#print axioms tail
#print axioms step_tail
end Detector.Boson.Weyl
