import SegalExpBase
import AllTimeDyson

/-! The strongly convergent field sum at any fixed particle cutoff has
growth 2‖k‖√m. This is an estimate on the cutoff alone. -/
open Filter Topology
noncomputable section
namespace Detector.Boson.Weyl
open Detector.Boson Detector.Shell
open ContinuousLinearMap (adjoint)
open scoped ComplexInnerProductSpace ComplexConjugate

theorem ann_bound (k : Coeff Labels) (m : ℕ) :
    ‖annihilator m k‖ ≤ ‖k‖ * Real.sqrt m := by
  apply le_of_tendsto' (ann_sum m k).norm
  intro s
  apply (lower_sum_bound m (fun i => conj (k i)) s).trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  simp only [Complex.norm_conj]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨norm_nonneg _,?_⟩
  have h := (coeff_square k).summable.sum_le_tsum s (fun i _ => sq_nonneg _)
  rw [(coeff_square k).tsum_eq] at h
  exact h

theorem segalCut_bound (k : Coeff Labels) (m : ℕ) :
    ‖segalCut m k‖ ≤ 2*‖k‖*Real.sqrt m := by
  refine (norm_add_le _ _).trans ?_
  rw [adjoint.norm_map, ← two_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ann_bound k m) (by norm_num)

theorem gen_smul (k : Coeff Labels) {m : ℕ} {x : F} (hx : P m x = x) (z : ℂ) :
    gen k (z • x) = z • gen k x := by
  have hv : P m (z • x) = z • x := by rw [map_smul,hx]
  rw [gen,gen,segal_core k hv,segal_core k hx,map_smul,smul_comm]

theorem segal_compress (k : Coeff Labels) (m : ℕ) (x : F) :
    P m (segal k (P m x)) = segalCut m k x := by
  have hp : P m (P m x) = P m x := by rw [p_nested,min_self]
  rw [segal_core k hp]
  have h := (P m).hasSum (segal_sum (m+1) k (P m x))
  simp only [term_compress (Nat.le_succ m)] at h
  exact h.unique (segal_sum m k x)

theorem gen_bound (k : Coeff Labels) {m : ℕ} {x : F} (hx : P m x = x) :
    ‖gen k x‖ ≤ 2*‖k‖*Real.sqrt ((m:ℝ)+1)*‖x‖ := by
  rw [gen,segal_core k hx,norm_smul,norm_neg,Complex.norm_I,one_mul,← Nat.cast_succ]
  exact ((segalCut (m+1) k).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (segalCut_bound k (m+1)) (norm_nonneg _))

theorem gen_skew (k : Coeff Labels) {m : ℕ} {x : F} (hx : P m x = x) :
    ⟪x,gen k x⟫ + ⟪gen k x,x⟫ = 0 := by
  simp only [gen,inner_smul_left,inner_smul_right,map_neg,Complex.conj_I,segal_symm k hx hx]
  ring

def data (k : Coeff Labels) : ParticleData F (2*‖k‖) where
  P := P
  G := fun _ => gen k
  C := fun m _ => -Complex.I • segalCut m k
  nonneg := by positivity
  nested := p_nested
  contract := p_contract
  symmetric := p_symmetric
  dense := p_dense
  raise := fun _ _ _ h => gen_core k h
  growth := fun _ _ _ h => gen_bound k h
  skew := fun _ _ _ h => gen_skew k h
  compress := fun m _ x => by
    rw [gen,map_smul,segal_compress,ContinuousLinearMap.smul_apply]
  continuous := fun _ => continuous_const

#print axioms ann_bound
#print axioms segalCut_bound
#print axioms gen_smul
#print axioms segal_compress
#print axioms gen_bound
#print axioms gen_skew
end Detector.Boson.Weyl
