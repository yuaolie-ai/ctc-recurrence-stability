import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Topology.Algebra.StarSubalgebra
import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.SpecificLimits.Normed
import Detector

/-! Maximal C*-norm of the twisted group polynomials and isometric extension.
No nondegeneracy, simplicity or amenability theorem is assumed. -/

open Filter Topology

namespace Detector.Shell

/-- Dyadic roots remove every fixed polynomial loss in a norm estimate. -/
theorem growth_bound (a b : ℝ) (_ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ)
    (h : ∀ n : ℕ, a ^ (2^n : ℕ) ≤ (((2^n : ℕ):ℝ) + 1)^k * b ^ (2^n : ℕ)) :
    a ≤ b := by
  by_contra! hba
  have ha : 0 < a := hb.trans_lt hba
  have hlim := (tendsto_pow_const_mul_const_pow_of_lt_one k (div_nonneg hb ha.le)
    ((div_lt_one ha).mpr hba)).comp (Nat.tendsto_pow_atTop_atTop_of_one_lt
      (show (1 : ℕ) < 2 by decide))
  have hlim' := hlim.const_mul ((2:ℝ)^k)
  rw [mul_zero] at hlim'
  obtain ⟨n,hn⟩ := (hlim'.eventually (gt_mem_nhds zero_lt_one)).exists
  let m := (2^n : ℕ)
  change (2:ℝ)^k * ((m:ℝ)^k * (b/a)^m) < 1 at hn
  have hm : 1 ≤ (m:ℝ) := by
    exact_mod_cast (show (1:ℕ) ≤ 2^n from Nat.one_le_pow n 2 (by decide))
  have hm' : (m:ℝ) + 1 ≤ 2 * m := by
    rw [two_mul]
    exact add_le_add_left hm _
  apply not_le_of_gt hn
  rw [← mul_assoc, ← mul_pow, div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos ha m), one_mul]
  exact (h n).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one) hm' k) (pow_nonneg hb m))

#print axioms growth_bound

end Detector.Shell


open Topology
namespace Detector.Shell
noncomputable section

variable {B C : Type*}
  [NormedRing B] [StarRing B] [NormedAlgebra ℂ B] [StarModule ℂ B] [CStarRing B]
  [NormedRing C] [StarRing C] [NormedAlgebra ℂ C] [CStarRing C]
  [CompleteSpace B] [CompleteSpace C]

/-- A unital isometric star morphism on a concrete normed star subalgebra
    extends to its C*-completion. The range of the extension is exactly
    the norm closure of the original range. -/
theorem extend_star_isometry (A : StarSubalgebra ℂ B)
    (φ : A →⋆ₐ[ℂ] C) (hφ : Isometry φ) :
    ∃ Φ : A.topologicalClosure →⋆ₐ[ℂ] C,
      Isometry Φ ∧ Function.Injective Φ ∧
      (∀ x : A, Φ (StarSubalgebra.inclusion A.le_topologicalClosure x) = φ x) ∧
      Set.range Φ = closure (Set.range φ) := by
  let j := StarSubalgebra.inclusion A.le_topologicalClosure
  have hj : Isometry j := isometry_iff_dist_eq.mpr (fun _ _ => rfl)
  have hd : DenseRange j := by
    show Dense (Set.range j)
    refine IsInducing.subtypeVal.dense_iff.mpr fun x => ?_
    have he : Subtype.val '' Set.range j = (A : Set B) := by
      ext b
      constructor
      · rintro ⟨_,⟨a,rfl⟩,rfl⟩
        exact a.property
      · intro hb
        exact ⟨j ⟨b,hb⟩, ⟨⟨b,hb⟩,rfl⟩, rfl⟩
    exact closure_mono (show (A : Set B) ⊆ Subtype.val '' Set.range j from he.ge)
      (show x.val ∈ closure (A : Set B) from x.property)
  let f := (hj.isUniformInducing.isDenseInducing hd).extend (⇑φ)
  have hf : Continuous f :=
    (uniformContinuous_uniformly_extend hj.isUniformInducing hd hφ.uniformContinuous).continuous
  have he (x : A) : f (j x) = φ x :=
    (hj.isUniformInducing.isDenseInducing hd).extend_eq hφ.continuous x
  have hIso : Isometry f := by
    refine isometry_iff_dist_eq.mpr (hd.induction_on₂ ?_ ?_)
    · exact isClosed_eq ((hf.comp continuous_fst).dist (hf.comp continuous_snd))
        (continuous_fst.dist continuous_snd)
    · intro a b
      rw [he,he,hφ.dist_eq,hj.dist_eq]
  let Φ : A.topologicalClosure →⋆ₐ[ℂ] C := {
    toFun := f
    map_one' := by rw [← map_one j, he, map_one]
    map_zero' := by rw [← map_zero j, he, map_zero]
    map_add' := by
      refine hd.induction_on₂ ?_ ?_
      · exact isClosed_eq (hf.comp (continuous_fst.add continuous_snd))
          ((hf.comp continuous_fst).add (hf.comp continuous_snd))
      · intro a b
        rw [← map_add j,he,he,he,map_add]
    map_mul' := by
      refine hd.induction_on₂ ?_ ?_
      · exact isClosed_eq (hf.comp (continuous_fst.mul continuous_snd))
          ((hf.comp continuous_fst).mul (hf.comp continuous_snd))
      · intro a b
        rw [← map_mul j,he,he,he,map_mul]
    commutes' := by
      intro c
      rw [← j.commutes c]
      exact (he _).trans (φ.commutes _)
    map_star' := by
      intro x
      refine hd.induction_on x ?_ ?_
      · exact isClosed_eq (hf.comp continuous_star) hf.star
      · intro a
        rw [← map_star j,he,he,map_star] }
  refine ⟨Φ,hIso,hIso.injective,he,?_⟩
  have hIm : f '' Set.range j = Set.range φ := by
    rw [← Set.range_comp, show f ∘ j = ⇑φ from funext he]
  change Set.range f = _
  rw [← hIm,hIso.isClosedEmbedding.closure_image_eq, hd.closure_range, Set.image_univ]

#print axioms extend_star_isometry
end
end Detector.Shell


namespace Detector.Weyl
noncomputable section
open scoped Classical
variable {X : Type} [AddCommGroup X]

/-- Every word of length n in S has a multiplicity vector bounded by n.
    The scalar phases in a twisted group algebra do not enlarge this set. -/
def box (s : Finset X) (n : ℕ) : Finset X :=
  Finset.univ.image (fun v : ↥s → Fin (n+1) => ∑ i : ↥s, (v i).val • i.val)

theorem box_card (s : Finset X) (n : ℕ) : (box s n).card ≤ (n+1)^s.card := by
  unfold box
  refine Finset.card_image_le.trans ?_
  simp [Fintype.card_fun]

theorem box_zero (s : Finset X) : (0 : X) ∈ box s 0 := by
  refine Finset.mem_image.mpr ⟨fun _ => 0,Finset.mem_univ _,?_⟩
  simp

theorem box_add {s : Finset X} {n : ℕ} {x y : X} (hx : x ∈ s) (hy : y ∈ box s n) :
    x + y ∈ box s (n+1) := by
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
  let i : ↥s := ⟨x,hx⟩
  let w : ↥s → Fin (n+1+1) := fun j =>
    ⟨(if j = i then 1 else 0) + (v j).val, by split <;> omega⟩
  refine Finset.mem_image.mpr ⟨w,Finset.mem_univ _,?_⟩
  dsimp only [w]
  simp only [add_smul,Finset.sum_add_distrib,ite_smul,one_smul,zero_smul]
  simp [i]

variable {ω : X → X → ℂ} {B C : Type*} [CStarAlgebra B] [CStarAlgebra C]

structure System (ω : X → X → ℂ) (B : Type*) [CStarAlgebra B] where
  gen : X → B
  unit : gen 0 = 1
  mul : ∀ x y, gen x * gen y = ω x y • gen (x+y)
  adj : ∀ x, star (gen x) = gen (-x)
  bound : ∀ x, ‖gen x‖ ≤ 1

variable (U : System ω B) (V : System ω C)

def FinitePair (s : Finset X) (b : B) (c : C) : Prop :=
  ∃ f : X → ℂ, (∑ i ∈ s, f i • U.gen i) = b ∧ (∑ i ∈ s, f i • V.gen i) = c

def Paired (b : B) (c : C) : Prop := ∃ s, FinitePair U V s b c

def Reads (U : System ω B) : Prop :=
  ∀ (s : Finset X) (f : X → ℂ), ∀ i ∈ s, ‖f i‖ ≤ ‖∑ j ∈ s, f j • U.gen j‖

variable {U V} {s t : Finset X} {b b' : B} {c c' : C}

theorem FinitePair.add (h : FinitePair U V s b c) (h' : FinitePair U V s b' c') :
    FinitePair U V s (b+b') (c+c') := by
  obtain ⟨f,rfl,rfl⟩ := h
  obtain ⟨g,rfl,rfl⟩ := h'
  exact ⟨fun i => f i + g i,by simp [add_smul,Finset.sum_add_distrib],
    by simp [add_smul,Finset.sum_add_distrib]⟩

theorem fp_sum {ι : Type} (r : Finset ι) (a : ι → B) (z : ι → C)
    (h : ∀ i ∈ r, FinitePair U V s (a i) (z i)) :
    FinitePair U V s (∑ i ∈ r, a i) (∑ i ∈ r, z i) := by
  induction r using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert i r hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem fp_single (U : System ω B) (V : System ω C) {x : X} (hx : x ∈ s) (a : ℂ) :
    FinitePair U V s (a • U.gen x) (a • V.gen x) := by
  exact ⟨fun i => if i = x then a else 0,by simp [ite_smul,hx],by simp [ite_smul,hx]⟩

theorem FinitePair.mono (h : FinitePair U V s b c) (hs : s ⊆ t) :
    FinitePair U V t b c := by
  obtain ⟨f,rfl,rfl⟩ := h
  exact fp_sum s _ _ (fun i hi => fp_single _ _ (hs hi) (f i))

theorem Paired.add (h : Paired U V b c) (h' : Paired U V b' c') :
    Paired U V (b+b') (c+c') := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := h'
  exact ⟨s ∪ t,(hs.mono Finset.subset_union_left).add (ht.mono Finset.subset_union_right)⟩


theorem FinitePair.mulOn (h : FinitePair U V s b c) (h' : FinitePair U V t b' c')
    {r : Finset X} (hh : ∀ i ∈ s, ∀ j ∈ t, i+j ∈ r) :
    FinitePair U V r (b*b') (c*c') := by
  obtain ⟨f,rfl,rfl⟩ := h
  obtain ⟨g,rfl,rfl⟩ := h'
  rw [Finset.sum_mul, Finset.sum_mul]
  apply fp_sum
  intro i hi
  rw [Finset.mul_sum,Finset.mul_sum]
  apply fp_sum
  intro j hj
  simp only [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,U.mul,V.mul,smul_smul]
  exact fp_single U V (hh i hi j hj) _

theorem Paired.mul (h : Paired U V b c) (h' : Paired U V b' c') :
    Paired U V (b*b') (c*c') := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := h'
  refine ⟨(s ×ˢ t).image (fun p => p.1 + p.2),hs.mulOn ht ?_⟩
  exact fun i hi j hj => Finset.mem_image.mpr ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,rfl⟩

theorem FinitePair.pow (h : FinitePair U V s b c) (n : ℕ) :
    FinitePair U V (box s n) (b^n) (c^n) := by
  induction n with
  | zero => simpa [U.unit,V.unit] using fp_single U V (box_zero s) 1
  | succ n ih =>
    rw [pow_succ',pow_succ']
    exact h.mulOn ih (fun _ hi _ hj => box_add hi hj)

theorem Paired.adjoint (h : Paired U V b c) : Paired U V (star b) (star c) := by
  obtain ⟨s,f,rfl,rfl⟩ := h
  refine ⟨s.image Neg.neg,?_⟩
  rw [star_sum,star_sum]
  apply fp_sum
  intro i hi
  rw [star_smul,star_smul,U.adj,V.adj]
  exact fp_single U V (Finset.mem_image_of_mem _ hi) _

theorem Paired.sub (h : Paired U V b c) (h' : Paired U V b' c') :
    Paired U V (b-b') (c-c') := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  refine h.add ?_
  obtain ⟨s,f,rfl,rfl⟩ := h'
  exact ⟨s,fun i => - f i,by simp,by simp⟩

theorem Paired.swap (h : Paired U V b c) : Paired V U c b := by
  obtain ⟨s,f,h₁,h₂⟩ := h
  exact ⟨s,f,h₂,h₁⟩

theorem paired_gen (U : System ω B) (V : System ω C) (x : X) :
    Paired U V (U.gen x) (V.gen x) := by
  exact ⟨{x},fun _ => 1,by simp,by simp⟩

theorem paired_scalar (U : System ω B) (V : System ω C) (z : ℂ) :
    Paired U V (algebraMap ℂ B z) (algebraMap ℂ C z) := by
  exact ⟨{0},fun _ => z,by simp [U.unit,Algebra.algebraMap_eq_smul_one],
    by simp [V.unit,Algebra.algebraMap_eq_smul_one]⟩

theorem FinitePair.estimate (h : FinitePair U V s b c) (hU : Reads U) :
    ‖c‖ ≤ (s.card : ℝ) * ‖b‖ := by
  obtain ⟨f,rfl,rfl⟩ := h
  suffices H : ‖∑ j ∈ s, f j • V.gen j‖ ≤ ∑ _i ∈ s, ‖∑ j ∈ s, f j • U.gen j‖ by simpa using H
  apply norm_sum_le_of_le
  intro i hi
  refine (norm_smul_le _ _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) (V.bound i)).trans (hU s f i hi)

theorem sqpow {x : B} (hx : star x = x) (n : ℕ) :
    ‖x ^ (2^n : ℕ)‖ = ‖x‖ ^ (2^n : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := CStarRing.norm_star_mul_self (x := x ^ (2^n : ℕ))
    rw [star_pow,hx] at h
    rw [pow_succ,pow_mul,pow_mul,sq,sq,h,ih]


/-- The coefficient estimate makes the norm maximal. Apply it to dyadic
    powers of P*P so the polynomial support factor disappears. -/
theorem Paired.norm_le (h : Paired U V b c) (hU : Reads U) : ‖c‖ ≤ ‖b‖ := by
  obtain ⟨s,hs⟩ := h.adjoint.mul h
  have hsq : ‖star c * c‖ ≤ ‖star b * b‖ := by
    apply Detector.Shell.growth_bound _ _ (norm_nonneg _) (norm_nonneg _) s.card
    intro n
    rw [← sqpow (x := star b * b) (by simp),← sqpow (x := star c * c) (by simp)]
    refine ((hs.pow _).estimate hU).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact_mod_cast box_card s (2^n)
  rw [CStarRing.norm_star_mul_self,CStarRing.norm_star_mul_self] at hsq
  nlinarith [norm_nonneg b,norm_nonneg c]

theorem Paired.unique (h : Paired U V b c) (h' : Paired U V b c') (hU : Reads U) :
    c = c' := by
  have H := (h.sub h').norm_le hU
  rw [sub_self,norm_zero,norm_le_zero_iff,sub_eq_zero] at H
  exact H

def System.alg (U : System ω B) := StarAlgebra.adjoin ℂ (Set.range U.gen)

theorem System.mem (U : System ω B) (x : X) : U.gen x ∈ U.alg :=
  StarAlgebra.subset_adjoin ℂ (Set.range U.gen) (Set.mem_range_self x)

theorem Paired.mem_right (h : Paired U V b c) : c ∈ V.alg := by
  obtain ⟨s,f,rfl,rfl⟩ := h
  exact sum_mem (fun i _ => V.alg.smul_mem (V.mem i) (f i))

theorem exists_pair (V : System ω C) (hb : b ∈ U.alg) :
    ∃ c, Paired U V b c := by
  induction hb using StarAlgebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨y,rfl⟩ := hx
    exact ⟨_,paired_gen U V y⟩
  | algebraMap r => exact ⟨_,paired_scalar U V r⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    exact ⟨_,hu.add hv⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    exact ⟨_,hu.mul hv⟩
  | star x _ hx =>
    obtain ⟨u,hu⟩ := hx
    exact ⟨_,hu.adjoint⟩

def assign (U : System ω B) (V : System ω C) (b : U.alg) : C :=
  (exists_pair V b.property).choose

theorem paired_assign (U : System ω B) (V : System ω C) (b : U.alg) :
    Paired U V b.val (assign U V b) := (exists_pair V b.property).choose_spec

def polynomialMap (V : System ω C) (hU : Reads U) : U.alg →⋆ₐ[ℂ] C where
  toFun := assign U V
  map_zero' := (paired_assign U V 0).unique (by simpa using paired_scalar U V 0) hU
  map_one' := (paired_assign U V 1).unique (by simpa using paired_scalar U V 1) hU
  map_add' x y := (paired_assign U V (x+y)).unique
    ((paired_assign U V x).add (paired_assign U V y)) hU
  map_mul' x y := (paired_assign U V (x*y)).unique
    ((paired_assign U V x).mul (paired_assign U V y)) hU
  commutes' z := (paired_assign U V _).unique (paired_scalar U V z) hU
  map_star' x := (paired_assign U V (star x)).unique (paired_assign U V x).adjoint hU

theorem polynomial_isometry (hU : Reads U) (hV : Reads V) :
    Isometry (polynomialMap V hU) := by
  rw [isometry_iff_dist_eq]
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  have h := (paired_assign U V x).sub (paired_assign U V y)
  exact le_antisymm (h.norm_le hU) (h.swap.norm_le hV)


theorem polynomial_range (V : System ω C) (hU : Reads U) :
    Set.range (polynomialMap V hU) = (V.alg : Set C) := by
  ext c
  constructor
  · rintro ⟨b,rfl⟩
    exact (paired_assign U V b).mem_right
  · intro hc
    obtain ⟨b,hb⟩ := exists_pair U (show c ∈ V.alg from hc)
    exact ⟨⟨b,hb.mem_right⟩,(paired_assign U V _).unique hb.swap hU⟩

abbrev System.closed (U : System ω B) := U.alg.topologicalClosure

instance closedCStar (U : System ω B) : CStarAlgebra U.closed := CStarAlgebra.mk

def System.W (U : System ω B) (x : X) : U.closed :=
  ⟨U.gen x,U.alg.le_topologicalClosure (U.mem x)⟩

/-- An isometric unital star homomorphism with exactly the generated closed range. -/
theorem complete_map (hU : Reads U) (hV : Reads V) :
    ∃ Φ : U.closed →⋆ₐ[ℂ] C, Isometry Φ ∧ Function.Injective Φ ∧
      (∀ x, Φ (U.W x) = V.gen x) ∧ Set.range Φ = (V.closed : Set C) := by
  obtain ⟨Φ,hiso,hinj,he,hr⟩ := Detector.Shell.extend_star_isometry U.alg
    (polynomialMap V hU) (polynomial_isometry hU hV)
  refine ⟨Φ,hiso,hinj,?_,?_⟩
  · intro x
    let a : U.alg := ⟨_,U.mem x⟩
    exact (he a).trans ((paired_assign U V a).unique (paired_gen U V x) hU)
  · rw [hr,polynomial_range]
    rfl

#print axioms box_card
#print axioms Paired.norm_le
#print axioms polynomial_isometry
#print axioms complete_map

end
end Detector.Weyl
