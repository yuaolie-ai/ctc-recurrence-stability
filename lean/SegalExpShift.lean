import SegalExpGraph

/-! Exact scalar commutator with powers of the displacement generator,
and its sum as an equality on the full selfadjoint graph. -/
open Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
namespace Detector.Boson.Weyl
open Detector.Boson Detector.Shell
open Detector.General.Affine
set_option maxHeartbeats 1500000

variable (k l : Coeff Labels)
def area (k l : Coeff Labels) := 2 * ⟪k,l⟫.im

theorem area_as_bracket : (area k l : ℂ) = -Complex.I * (⟪k,l⟫ - ⟪l,k⟫) := by
  rw [show ⟪l,k⟫ = conj ⟪k,l⟫ from (inner_conj_symm _ _).symm]
  unfold area
  generalize ⟪k,l⟫ = z
  apply Complex.ext <;> simp
  ring

theorem gen_add {i j : ℕ} {x y : F} (hx : P i x = x) (hy : P j y = y) :
    gen l (x+y) = gen l x + gen l y := by
  have hu : P (i+j) x = x :=
    (data l).proj_mono (i := i) (j := i+j) (x := x) (Nat.le_add_right _ _) hx
  have hv : P (i+j) y = y :=
    (data l).proj_mono (i := j) (j := i+j) (x := y) (Nat.le_add_left _ _) hy
  have hw : P (i+j) (x+y) = x+y := by rw [map_add,hu,hv]
  simp only [gen,segal_core l hu,segal_core l hv,segal_core l hw,map_add,smul_add]

theorem commute_gen {m : ℕ} {x : F} (hx : P m x = x) :
    segal k (gen l x) = gen l (segal k x) + (area k l : ℂ) • x := by
  have hy : P (m+1) (-Complex.I • segal l x) = -Complex.I • segal l x :=
    gen_core l hx
  have hh : segal k (-Complex.I • segal l x) = -Complex.I • segal k (segal l x) := by
    rw [segal_core k hy,segal_core k (segal_raise l hx),map_smul]
  rw [gen,gen,hh,area_as_bracket,mul_smul,← segal_commute k l hx]
  module

theorem commute_power {m : ℕ} {x : F} (hx : P m x = x) (n : ℕ) :
    segal k (power l x (n+1)) =
      power l (segal k x) (n+1) + (((n:ℂ)+1) * (area k l : ℂ)) • power l x n := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero,zero_add,one_mul, power] using commute_gen k l hx
  | succ n ih =>
    have ht : P (m+n) ((((n:ℂ)+1)*(area k l:ℂ)) • power l x n) =
        (((n:ℂ)+1)*(area k l:ℂ)) • power l x n := by
      rw [map_smul,power_core l hx]
    change segal k (gen l (power l x (n+1))) =
      gen l (power l (segal k x) (n+1)) + _ • power l x (n+1)
    rw [commute_gen k l (power_core l hx (n+1)),ih,
      gen_add l (power_core l (segal_raise k hx) (n+1)) ht,
      gen_smul l (power_core l hx n),Nat.cast_succ,
      show gen l (power l x n) = power l x (n+1) from rfl]
    module

theorem weight_mul (t : ℝ) (n : ℕ) :
    weight t (n+1) * ((n:ℂ)+1) = (t:ℂ) * weight t n := by
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [weight,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ']
  rw [mul_comm _ ((n:ℂ)+1),← mul_div_assoc, mul_div_mul_left _ _ hn,mul_div_assoc]

theorem weak_translate {x y : F} (hw : weakGraph k x y)
    {m : ℕ} {v : F} (hv : P m v = v) (t : ℝ) :
    ⟪y,displacement l t v⟫ - ⟪x,displacement l t (segal k v)⟫ =
      (t:ℂ) * (area k l : ℂ) * ⟪x,displacement l t v⟫ := by
  have hi := ((innerSL ℂ y).hasSum (series l t hv)).sub
    ((innerSL ℂ x).hasSum (series l t (segal_raise k hv)))
  have hh := (hasSum_nat_add_iff' 1).mpr hi
  rw [Finset.sum_range_one] at hh
  have hz : (innerSL ℂ y) (weight t 0 • power l v 0) -
      (innerSL ℂ x) (weight t 0 • power l (segal k v) 0) = 0 := by
    simp [power,weight,hw _ _ hv]
  rw [hz,sub_zero] at hh
  apply hh.unique
  refine (((innerSL ℂ x).hasSum (series l t hv)).mul_left _).congr_fun ?_
  intro n
  change ⟪y,weight t (n+1) • power l v (n+1)⟫ -
    ⟪x,weight t (n+1) • power l (segal k v) (n+1)⟫ =
      (t:ℂ) * (area k l:ℂ) * ⟪x,weight t n • power l v n⟫
  simp only [inner_smul_right,← hw _ _ (power_core l hv (n+1)),commute_power k l hv,
    inner_add_right]
  linear_combination (area k l : ℂ) * ⟪x,power l v n⟫ * weight_mul t n

theorem translate {x y : F} (hw : weakGraph k x y) (t : ℝ) :
    weakGraph k (displacement l t x)
      (displacement l t (y + ((t * area k l:ℝ):ℂ) • x)) := by
  intro m v hv
  have h := weak_translate k l hw hv (-t)
  rw [pair_flip (weak_autonomous l),pair_flip (weak_autonomous l),inner_add_left,
    inner_smul_left,Complex.conj_ofReal,Complex.ofReal_mul]
  rw [Complex.ofReal_neg] at h
  linear_combination -h

theorem translate_iff (x y : F) (t : ℝ) :
    weakGraph k x y ↔ weakGraph k (displacement l t x)
      (displacement l t (y + ((t * area k l:ℝ):ℂ) • x)) := by
  refine ⟨fun h => translate k l h t,fun h => ?_⟩
  have h' := translate k l h (-t)
  simpa only [inverse l t,neg_mul,Complex.ofReal_neg,neg_smul,← map_smul,← map_neg,← map_add,
    add_neg_cancel_right,LinearIsometryEquiv.symm_apply_apply] using h'

#print axioms area_as_bracket
#print axioms gen_add
#print axioms commute_gen
#print axioms commute_power
#print axioms weight_mul
#print axioms weak_translate
#print axioms translate
#print axioms translate_iff
end Detector.Boson.Weyl
