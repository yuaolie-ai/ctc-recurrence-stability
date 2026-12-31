import WeylNorm
import CompactTime

namespace Detector.Weyl
open scoped Classical ComplexInnerProductSpace
noncomputable section

abbrev H (X : Type) := lp (fun _ : X => ℂ) 2

variable {X : Type} [AddCommGroup X] (ω : X → X → ℂ) (hn : ∀ x y, ‖ω x y‖ = 1)

include hn in
private theorem translate_sum (x : X) (v : H X) (s : Finset X) :
    ∑ z ∈ s, ‖ω x (z-x) * v (z-x)‖ ^ (2 : ENNReal).toReal ≤ ‖v‖ ^ (2 : ENNReal).toReal := by
  let g : X → X := fun z => z - x
  have hi : Function.Injective g := fun _ _ h => sub_left_inj.mp h
  have hs := lp.sum_rpow_le_norm_rpow (by norm_num) v (s.image g)
  rw [Finset.sum_image hi.injOn] at hs
  simpa only [norm_mul,hn,one_mul] using hs

/-- The left regular representation of a discrete twisted additive group. -/
def left (x : X) : H X →L[ℂ] H X :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun z => ω x (z-x) * v (z-x), memℓp_gen' (translate_sum ω hn x v)⟩
      map_add' := by
        intro v w
        apply lp.ext
        funext z
        exact mul_add _ _ _
      map_smul' := by
        intro c v
        apply lp.ext
        funext z
        change ω x (z-x) * (c * v (z-x)) = c * (ω x (z-x) * v (z-x))
        ring } 1 (by
      intro v
      rw [one_mul]
      exact lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _) (translate_sum ω hn x v))

theorem left_apply (x : X) (v : H X) (z : X) :
    left ω hn x v z = ω x (z-x) * v (z-x) := rfl

variable (h0 : ∀ x, ω 0 x = 1) (hd : ∀ x, ω (-x) x = 1)
    (hc : ∀ x y z, ω x y * ω (x+y) z = ω y z * ω x (y+z))

include h0 in
theorem left_zero : left ω hn 0 = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext z
  rw [left_apply,h0,sub_zero,one_mul]
  rfl

include hc in
theorem left_mul (x y : X) :
    left ω hn x * left ω hn y = ω x y • left ω hn (x+y) := by
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext z
  change left ω hn x (left ω hn y v) z = ω x y * left ω hn (x+y) v z
  have ht := hc x y (z-(x+y))
  rw [show y+(z-(x+y)) = z-x by abel] at ht
  rw [left_apply,left_apply,left_apply,show z-x-y = z-(x+y) by abel,← mul_assoc,← mul_assoc,ht]
  ring

include h0 hd hc in
theorem left_inv (x : X) (v : H X) : left ω hn (-x) (left ω hn x v) = v := by
  change (left ω hn (-x) * left ω hn x) v = v
  rw [left_mul ω hn hc, hd,one_smul,neg_add_cancel,left_zero ω hn h0]
  rfl

include h0 hd hc in
def leftIso (x : X) : H X ≃ₗᵢ[ℂ] H X where
  toLinearEquiv := LinearEquiv.ofLinear (left ω hn x).toLinearMap (left ω hn (-x)).toLinearMap
    (LinearMap.ext (fun v => by simpa only [neg_neg] using left_inv ω hn h0 hd hc (-x) v))
    (LinearMap.ext (left_inv ω hn h0 hd hc x))
  norm_map' v := by
    change ‖left ω hn x v‖ = ‖v‖
    have h (y : X) (w : H X) : ‖left ω hn y w‖ ≤ ‖w‖ :=
      lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _) (translate_sum ω hn y w)
    exact le_antisymm (h _ _) (by simpa only [left_inv ω hn h0 hd hc] using h (-x) (left ω hn x v))

include h0 hd hc in
theorem left_star (x : X) : star (left ω hn x) = left ω hn (-x) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℂ
  intro w
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  have h := (leftIso ω hn h0 hd hc x).inner_map_map (left ω hn (-x) v) w
  change ⟪left ω hn x (left ω hn (-x) v), left ω hn x w⟫ = _ at h
  have hv : left ω hn x (left ω hn (-x) v) = v := by
    simpa only [neg_neg] using left_inv ω hn h0 hd hc (-x) v
  rw [hv] at h
  exact h

#print axioms left_zero
#print axioms left_mul
#print axioms left_star

theorem left_norm_le (x : X) : ‖left ω hn x‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  exact lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _) (translate_sum ω hn x v)

theorem coefficient {Y : Type} [AddCommGroup Y] (j : Y →+ X) (hj : Function.Injective j)
    (s : Finset Y) (c : Y → ℂ) {x : Y} (hx : x ∈ s) :
    ‖c x‖ ≤ ‖∑ y ∈ s, c y • left ω hn (j y)‖ := by
  let v : H X := lp.single 2 0 1
  let A := ∑ y ∈ s, c y • left ω hn (j y)
  have hv : ‖v‖ = 1 := by
    rw [show v = lp.single 2 0 1 from rfl, lp.norm_single (by norm_num), norm_one]
  have h : A v (j x) = c x * ω (j x) 0 := by
    unfold A
    rw [ContinuousLinearMap.sum_apply, lp.coeFn_sum, Finset.sum_apply,
      Finset.sum_eq_single_of_mem x hx]
    · change c x * (ω (j x) (j x - j x) * v (j x - j x)) = _
      rw [sub_self, show v 0 = 1 from lp.single_apply_self _ _ _, mul_one]
    · intro y _ hy
      have hne : j x - j y ≠ 0 := sub_ne_zero.mpr (hj.ne (Ne.symm hy))
      change c y * (ω (j y) (j x - j y) * v (j x - j y)) = 0
      rw [show v _ = 0 from lp.single_apply_ne _ _ _ hne, mul_zero, mul_zero]
  have hle := (lp.norm_apply_le_norm (by norm_num) (A v) (j x)).trans (A.le_opNorm v)
  rw [h, norm_mul, hn, hv, mul_one, mul_one] at hle
  exact hle

#print axioms left_norm_le
#print axioms coefficient

structure Cocycle (X : Type) [AddCommGroup X] where
  phase : X → X → ℂ
  norm : ∀ x y, ‖phase x y‖ = 1
  zero : ∀ x, phase 0 x = 1
  inv : ∀ x, phase (-x) x = 1
  law : ∀ x y z, phase x y * phase (x+y) z = phase y z * phase x (y+z)

namespace Cocycle
variable {Y : Type} [AddCommGroup Y] (μ : Cocycle X) (ν : Cocycle Y)

def reg : System μ.phase (H X →L[ℂ] H X) where
  gen := left μ.phase μ.norm
  unit := left_zero _ _ μ.zero
  mul := left_mul _ _ μ.law
  adj := left_star _ _ μ.zero μ.inv μ.law
  bound := left_norm_le _ _

theorem reads : Reads μ.reg :=
  fun s f _ hi => coefficient μ.phase μ.norm (AddMonoidHom.id X) Function.injective_id s f hi

theorem maximal_norm {A : Type*} [CStarAlgebra A] (U : System μ.phase A)
    (s : Finset X) (f : X → ℂ) :
    ‖∑ i ∈ s, f i • U.gen i‖ ≤ ‖∑ i ∈ s, f i • μ.reg.gen i‖ :=
  Paired.norm_le (U := μ.reg) (V := U) ⟨s,f,rfl,rfl⟩ μ.reads

abbrev CCR := ↥μ.reg.closed
def W (x : X) : μ.CCR := μ.reg.W x

theorem W_inj : Function.Injective μ.W := by
  intro x y he
  have he' : left μ.phase μ.norm x = left μ.phase μ.norm y := congrArg Subtype.val he
  by_contra hxy
  let v : H X := lp.single 2 0 1
  have hh := congrArg (fun a : H X →L[ℂ] H X => a v x) he'
  dsimp only at hh
  rw [left_apply,left_apply,sub_self,show v 0 = 1 from lp.single_apply_self _ _ _,
    show v (x-y) = 0 from lp.single_apply_ne _ _ _ (sub_ne_zero.mpr hxy),mul_zero,mul_one] at hh
  have hu := μ.norm x 0
  rw [hh,norm_zero] at hu
  exact zero_ne_one hu

variable (j : X →+ Y) (hm : ∀ x y, ν.phase (j x) (j y) = μ.phase x y)

include hm in
def restricted : System μ.phase ν.CCR where
  gen x := ν.W (j x)
  unit := by rw [map_zero]; exact Subtype.ext ν.reg.unit
  mul x y := by rw [map_add,← hm]; exact Subtype.ext (ν.reg.mul _ _)
  adj x := by rw [map_neg]; exact Subtype.ext (ν.reg.adj _)
  bound x := ν.reg.bound _

theorem restricted_reads (hj : Function.Injective j) :
    Reads (restricted μ ν j hm) := by
  intro s f x hx
  have he : (∑ y ∈ s, f y • ν.W (j y) : ν.CCR).val =
      ∑ y ∈ s, f y • left ν.phase ν.norm (j y) := by
    exact map_sum (ν.reg.closed.subtype) (fun y => f y • ν.W (j y)) s
  have h := coefficient ν.phase ν.norm j hj s f hx
  rw [← he] at h
  exact h

/-- Generator-preserving inclusion of the norm completions, with exact range. -/
def Embeds (μ : Cocycle X) (ν : Cocycle Y) (j : X →+ Y) : Prop :=
  ∃ Φ : μ.CCR →⋆ₐ[ℂ] ν.CCR, Isometry Φ ∧ Function.Injective Φ ∧
    (∀ x, Φ (μ.W x) = ν.W (j x)) ∧
    Set.range Φ = (StarAlgebra.adjoin ℂ (Set.range (fun x => ν.W (j x)))).topologicalClosure

include hm in
theorem embeds_iff : Embeds μ ν j ↔ Function.Injective j := by
  constructor
  · rintro ⟨Φ,_,hΦ,he,_⟩ x y h
    apply μ.W_inj
    apply hΦ
    rw [he,he,h]
  · intro hj
    exact complete_map μ.reads (restricted_reads μ ν j hm hj)

#print axioms maximal_norm
#print axioms W_inj
#print axioms embeds_iff
end Cocycle
end
end Detector.Weyl
