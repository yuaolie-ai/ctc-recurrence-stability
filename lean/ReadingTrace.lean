import ReadingPaths
import Population
open scoped ComplexInnerProductSpace ComplexConjugate
open Detector Detector.Return Detector.Trial Detector.Resonant Detector.Tolerance Detector.Spectral
open Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
namespace Detector.Reading
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {x y : H} {U : H ≃ₗᵢ[ℂ] H}


open Detector.Marginal

def D (ρ σ : H →L[ℂ] H) := singularNorm (ρ - σ)/2

section Distance
variable [CompleteSpace H] {ρ σ τ : H →L[ℂ] H}

theorem triangle (hr : NormalState ρ) (hs : NormalState σ) (ht : NormalState τ) :
    D ρ τ ≤ D ρ σ + D σ τ := by
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℂ H
  unfold D
  rw [← add_div,← (trace_duality b (mixed_difference hr ht)).2.2.1,
    ← (trace_duality b (mixed_difference hr hs)).2.2.1,
    ← (trace_duality b (mixed_difference hs ht)).2.2.1]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  change sSup (dualValues b (ρ-τ)) ≤ sSup (dualValues b (ρ-σ)) + sSup (dualValues b (σ-τ))
  refine csSup_le ⟨_,0,by simp,rfl⟩ ?_
  rintro _ ⟨A,hA,rfl⟩
  have h₁ := (trace_duality b (mixed_difference hr hs)).1 A hA
  have h₂ := (trace_duality b (mixed_difference hs ht)).1 A hA
  rw [show ρ - τ = ρ - σ + (σ - τ) by abel]
  simp only [ContinuousLinearMap.add_apply,map_add,inner_add_right]
  rw [h₁.tsum_add h₂]
  apply (norm_add_le _ _).trans
  exact add_le_add
    (le_csSup ((trace_class_iff b _).mp (mixed_difference hr hs)) ⟨A,hA,rfl⟩)
    (le_csSup ((trace_class_iff b _).mp (mixed_difference hs ht)) ⟨A,hA,rfl⟩)

theorem reverse_le (hr : NormalState ρ) (hs : NormalState σ) :
    D ρ σ ≤ D σ ρ := by
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℂ H
  unfold D
  rw [← (trace_duality b (mixed_difference hr hs)).2.2.1,
    ← (trace_duality b (mixed_difference hs hr)).2.2.1]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  change sSup (dualValues b (ρ-σ)) ≤ sSup (dualValues b (σ-ρ))
  refine csSup_le ⟨_,0,by simp,rfl⟩ ?_
  rintro _ ⟨A,hA,rfl⟩
  apply le_csSup ((trace_class_iff b _).mp (mixed_difference hs hr))
  refine ⟨A,hA,?_⟩
  rw [show ρ-σ = -(σ-ρ) by abel]
  simp only [ContinuousLinearMap.neg_apply,map_neg,inner_neg_right,tsum_neg,norm_neg]

omit [CompleteSpace H] in
theorem pure_motion (U : H ≃ₗᵢ[ℂ] H) (x : H) :
    evolve U (rankOne x) = rankOne (U x) := by
  ext1 v
  rw [evolve_apply]
  change U (⟪x,U.symm v⟫ • x) = ⟪U x,v⟫ • U x
  have h := U.inner_map_map x (U.symm v)
  rw [U.apply_symm_apply] at h
  rw [h,map_smul]

omit [CompleteSpace H] in
theorem no_increase (U : H ≃ₗᵢ[ℂ] H) (x : H) (σ : H →L[ℂ] H) :
    distance (U x) (evolve U σ) ≤ distance x σ := by
  apply distance_le
  intro v hv
  have h := test_le x σ (U.symm v) (by simpa using hv)
  rw [← U.inner_map_map x (U.symm v),← U.inner_map_map (U.symm v) (σ (U.symm v)),
      U.apply_symm_apply] at h
  rw [evolve_apply]
  exact h

theorem invariant_pure (U : H ≃ₗᵢ[ℂ] H) (hx : ‖x‖ = 1) (hs : NormalState σ) :
    D (evolve U (rankOne x)) (evolve U σ) = D (rankOne x) σ := by
  have h : distance (U x) (evolve U σ) = distance x σ := by
    apply le_antisymm (no_increase U x σ)
    have k := no_increase U.symm (U x) (evolve U σ)
    have he : evolve U.symm (evolve U σ) = σ := by
      ext1 v
      simp only [evolve_apply,LinearIsometryEquiv.symm_symm,LinearIsometryEquiv.symm_apply_apply]
    rwa [U.symm_apply_apply,he] at k
  rw [D,D,pure_motion,singular_distance (by simpa using hx) (normal_evolve U hs),
    singular_distance hx hs,h]

/-- 20. The three legs compare P to its own output, with two intermediate states. -/
theorem detour (U : H ≃ₗᵢ[ℂ] H) (hx : ‖x‖ = 1) (hs : NormalState σ) :
    let p := rankOne x
    Tolerance.residual U p ≤ D (evolve U p) (evolve U σ) + Tolerance.residual U σ + D σ p ∧
    D (evolve U p) (evolve U σ) + Tolerance.residual U σ + D σ p =
      2 * D p σ + Tolerance.residual U σ := by
  intro p
  have hp : NormalState p := normal_pure hx
  have hh := normal_evolve U hp
  have ht := normal_evolve U hs
  constructor
  · exact (triangle hh hs hp).trans
      (add_le_add (triangle hh ht hs) le_rfl)
  · rw [le_antisymm (reverse_le hs hp) (reverse_le hp hs)]
    dsimp only [p]
    rw [invariant_pure U hx hs]
    ring

end Distance

/-- The four entries are evaluated in the ordered pair of eigenvectors.
The complement has no imposed dimension. -/
def block (x y : H) (A : H →L[ℂ] H) (a b c d : ℂ) : Prop :=
  ⟪x,A x⟫ = a ∧ ⟪x,A y⟫ = b ∧ ⟪y,A x⟫ = c ∧ ⟪y,A y⟫ = d

theorem input_block (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ho : ⟪x,y⟫ = 0) :
    block x y (rankOne (plus x y)) (1/2) (1/2) (1/2) (1/2) := by
  have h (u v : H) (hu : ⟪u,x⟫ + ⟪u,y⟫ = 1) (hv : ⟪x,v⟫ + ⟪y,v⟫ = 1) :
      ⟪u,rankOne (plus x y) v⟫ = 1/2 := by
    change ⟪u,⟪plus x y,v⟫ • plus x y⟫ = _
    rw [inner_smul_right,plus,inner_smul_left,inner_smul_right,map_inv₀,Complex.conj_ofReal,
      inner_add_left,inner_add_right,hu,hv,mul_one,half_factor]
  refine ⟨h _ _ ?_ ?_,h _ _ ?_ ?_,h _ _ ?_ ?_,h _ _ ?_ ?_⟩ <;>
    simp [ho,ortho_swap ho,inner_self_eq_norm_sq_to_K,hx,hy]

/-- 21. Diagonal probabilities stay put while opposite phases rotate the coherences. -/
theorem outputs {a b : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ho : ⟪x,y⟫ = 0)
    (hA : U x = ph a • x) (hB : U y = ph b • y) :
    block x y (evolve U (rankOne (plus x y))) (1/2) (ph (a-b)/2) (ph (-(a-b))/2) (1/2) := by
  obtain ⟨xx,xy,yx,yy⟩ := input_block hx hy ho
  unfold block
  rw [evolve_entry hx hx hA hA,evolve_entry hx hy hA hB,evolve_entry hy hx hB hA,
    evolve_entry hy hy hB hB,xx,xy,yx,yy,ph_gap,ph_gap,ph_gap,ph_gap,
    sub_self,sub_self,neg_sub,show ph 0 = 1 by simp [ph]]
  simp only [one_mul,mul_one_div,and_self]

/-- 22. The interference term is forced to vanish by endpoint agreement. -/
theorem bright [CompleteSpace H] {σ : H →L[ℂ] H} {z w : ℂ}
    (hs : NormalState σ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ho : ⟪x,y⟫ = 0)
    (hA : U x = z • x) (hB : U y = w • y) (hne : z ≠ w)
    (hf : ∀ v, U (σ v) = σ (U v)) :
    (⟪plus x y,σ (plus x y)⟫).re = ((⟪x,σ x⟫).re + (⟪y,σ y⟫).re)/2 + (⟪x,σ y⟫).re ∧
    (⟪plus x y,σ (plus x y)⟫).re ≤ 1/2 ∧
    1/2 ≤ D (rankOne (plus x y)) σ := by
  have h0 := PhaseWitness.cross_zero hx hA hB hne hf
  have h1 := PhaseWitness.cross_zero hy hB hA (Ne.symm hne) hf
  have hh : (⟪plus x y,σ (plus x y)⟫).re = ((⟪x,σ x⟫).re + (⟪y,σ y⟫).re)/2 := by
    rw [plus,map_smul,inner_smul_left,inner_smul_right,map_inv₀,Complex.conj_ofReal,
      ← mul_assoc,half_factor,map_add,inner_add_left,inner_add_right,inner_add_right,h0,h1]
    norm_num [Complex.mul_re]
    ring
  have hle : (⟪plus x y,σ (plus x y)⟫).re ≤ 1/2 := by linarith [pair_test hs hx hy ho]
  refine ⟨by simp [hh,h0],hle,?_⟩
  have hn := (orthonormal_pair hx hy ho).1
  rw [D,singular_distance hn hs]
  have h := test_le (plus x y) σ (plus x y) hn.le
  rw [inner_self_eq_norm_sq_to_K,hn,RCLike.ofReal_one,one_pow,norm_one,one_pow] at h
  linarith [(abs_le.mp h).2]

end Detector.Reading

namespace Detector.Boson.Smear
open Detector.Boson.Graph Asymptotics

universe u
/-- 27. Specialize the previous paper's concrete result. This is not an
application of the exact two-branch price to a vector with leakage. -/
theorem previous_distance {T a : ℝ} {q : ℕ} (p : Smear a)
    (hT : 0 < T) (hq : 0 < q) (ha : 0 < a) (haq : a < T/(4*q))
    {κ : Type u} (b : HilbertBasis κ ℂ (Joint F)) :
    let d := p.modes hT referenceAxis_unit
    let α := (d.field.probe 0 q).e
    let cost := fun c => singularGap b α (group d q hT c T)
    cost 0 = 0 ∧ ((fun c => cost c - 1/2) =O[𝓝[≠] (0:ℝ)] (fun c => c^2)) := by
  have h := (theorem42_full.{u,0} p hT hq ha haq).2.2.2.2 b
  exact ⟨h.2.1,h.2.2.2.1⟩
end Detector.Boson.Smear

#print axioms Detector.Reading.triangle
#print axioms Detector.Reading.reverse_le
#print axioms Detector.Reading.pure_motion
#print axioms Detector.Reading.no_increase
#print axioms Detector.Reading.invariant_pure
#print axioms Detector.Reading.detour
#print axioms Detector.Reading.input_block
#print axioms Detector.Reading.outputs
#print axioms Detector.Reading.bright
#print axioms Detector.Boson.Smear.previous_distance
