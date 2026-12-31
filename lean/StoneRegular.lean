import AffineEvolutionDomain

/-! Resolvent identities proved on the graph.  No spectral measure or
functional calculus of an unbounded operator is used. -/

open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 170000
namespace Detector.Stone
open Detector.Generator
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {K : H → H → Prop}

structure Reg (K : H → H → Prop) (r : ℝ) where
  R : H →L[ℂ] H
  B : H →L[ℂ] H
  graph : ∀ x, K (R x) (B x)
  eqn : ∀ x, R x + ((r:ℂ)*Complex.I) • B x = x
  contract : ∀ x, ‖R x‖ ≤ ‖x‖

namespace Reg
variable {r s : ℝ} (hk : AdjGraph K) (P : Reg K r) (Q : Reg K (-r))
include hk

theorem dual_R (x y : H) : ⟪P.R x,y⟫ = ⟪x,Q.R y⟫ := by
  have he := (hk _ _).mp (P.graph x) _ _ (Q.graph y)
  calc
    _ = ⟪P.R x,Q.R y + (((-r:ℝ):ℂ)*Complex.I) • Q.B y⟫ := by rw [Q.eqn]
    _ = ⟪P.R x + ((r:ℂ)*Complex.I) • P.B x,Q.R y⟫ := by
      rw [inner_add_right,inner_smul_right,inner_add_left,inner_smul_left,he,
        map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,mul_neg,neg_mul]
    _ = _ := by rw [P.eqn]

theorem dual_B (x y : H) : ⟪P.B x,y⟫ = ⟪x,Q.B y⟫ := by
  have he := (hk _ _).mp (P.graph x) _ _ (Q.graph y)
  calc
    _ = ⟪P.B x,Q.R y + (((-r:ℝ):ℂ)*Complex.I) • Q.B y⟫ := by rw [Q.eqn]
    _ = ⟪P.R x + ((r:ℂ)*Complex.I) • P.B x,Q.B y⟫ := by
      rw [inner_add_right,inner_smul_right,inner_add_left,inner_smul_left,he,
        map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,mul_neg,neg_mul]
    _ = _ := by rw [P.eqn]

include Q
theorem on_graph {x y : H} (h : K x y) : P.B x = P.R y := by
  apply ext_inner_right ℂ
  intro z
  rw [dual_B hk P Q,dual_R hk P Q]
  exact (hk _ _).mp h _ _ (Q.graph z)

theorem through {x y : H} (h : K x y) : K (P.B x) (P.B y) := by
  rw [on_graph hk P Q h]
  exact P.graph y

theorem solve {x y : H} (h : K x y) : P.B (x + ((r:ℂ)*Complex.I) • y) = y := by
  rw [map_add,map_smul,on_graph hk P Q h,P.eqn]

theorem commute (V : Reg K s) (W : Reg K (-s)) (x : H) :
    P.B (V.B x) = V.B (P.B x) := by
  have he := solve hk P Q (through hk V W (P.graph x))
  rwa [← map_smul,← map_add,P.eqn] at he

omit hk Q in
theorem estimate {x y : H} (he : P.B x = P.R y) :
    ‖P.R x - x‖ ≤ |r| * ‖y‖ := by
  have hh : P.R x - x = -(((r:ℂ)*Complex.I) • P.B x) := by
    rw [sub_eq_iff_eq_add',← sub_eq_add_neg,eq_sub_iff_add_eq]
    exact P.eqn x
  rw [hh,he,norm_neg,norm_smul,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (P.contract y) (abs_nonneg r)

#print axioms dual_R
#print axioms dual_B
#print axioms on_graph
#print axioms through
#print axioms solve
#print axioms commute
#print axioms estimate
end Reg
end Detector.Stone
