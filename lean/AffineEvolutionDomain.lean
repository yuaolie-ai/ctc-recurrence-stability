import AffineEvolutionGroup

/-!
# The graph of the perturbed generator

For a strongly continuous unitary group, the generator defined by the
strong derivative automatically has dense domain and is self-adjoint.
This supplies those hypotheses both for the free and the perturbed group.
-/
open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace Interval
noncomputable section
set_option maxHeartbeats 1300000
namespace Detector.General.Affine
open Detector.Generator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : H → H → Prop} {U : ℝ → H ≃ₗᵢ[ℂ] H} (hU : Autonomous K U)

private theorem primitive_deriv {f : ℝ → H} (hc : Continuous f) (t : ℝ) :
    HasDerivAt (fun r => ∫ u in (0:ℝ)..r, f u) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

include hU

/-- The average on [0,h] of a strongly continuous orbit is in the
generator domain. -/
theorem average_mem (x : H) (h : ℝ) :
    K (h⁻¹ • ∫ r in (0:ℝ)..h, U r x) (Complex.I • h⁻¹ • (U h x - x)) := by
  let F := fun r => ∫ u in (0:ℝ)..r, U u x
  have d (t : ℝ) : HasDerivAt F (U t x) t := primitive_deriv (hU.strong x) t
  have dc : HasDerivAt (fun t => F (t+h)) (U h x) 0 := by
    simpa only [zero_add,one_smul] using
      (d (0+h)).scomp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).add_const h)
  have da := (dc.sub (d 0)).const_smul h⁻¹
  rw [hU.zero] at da
  rw [hU.generator,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  refine da.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  dsimp only [F]
  have hc (a b : ℝ) : IntervalIntegrable (fun u => U u x) volume a b :=
    (hU.strong x).intervalIntegrable _ _
  rw [intervalIntegral.integral_interval_sub_left (hc 0 (t+h)) (hc 0 t)]
  change (U t : H →L[ℂ] H) (h⁻¹ • ∫ u in (0:ℝ)..h, U u x) = _
  rw [ContinuousLinearMap.map_smul_of_tower,
    ← (U t : H →L[ℂ] H).intervalIntegral_comp_comm (hc 0 h)]
  change h⁻¹ • (∫ u in (0:ℝ)..h, U t (U u x)) = _
  simp_rw [← hU.add]
  rw [intervalIntegral.integral_comp_add_left (fun u => U u x),add_zero]

theorem dense_domain : Dense {x | ∃ y, K x y} := by
  intro x
  have ht := (primitive_deriv (hU.strong x) 0).tendsto_slope_zero
  simp only [zero_add,hU.zero,intervalIntegral.integral_same,sub_zero] at ht
  exact mem_closure_of_tendsto ht (Eventually.of_forall (fun h => ⟨_, average_mem hU x h⟩))

omit [CompleteSpace H] in
theorem pair_flip (t : ℝ) (x v : H) : ⟪U t x,v⟫ = ⟪x,U (-t) v⟫ := by
  rw [← (U t).inner_map_map x (U (-t) v),← hU.add,add_neg_cancel,hU.zero]

omit [CompleteSpace H] in
theorem symmetric_graph {x y v z : H} (hx : K x y) (hv : K v z) : ⟪x,z⟫ = ⟪y,v⟫ := by
  have dh := pairing_zero ((hU.generator x y).mp hx) ((hU.generator v z).mp hv)
  simp only [LinearIsometryEquiv.inner_map_map,hU.zero] at dh
  exact (sub_eq_zero.mp ((mul_eq_zero.mp (dh.unique
    (hasDerivAt_const (0:ℝ) ⟪x,v⟫))).resolve_left Complex.I_ne_zero)).symm

omit [CompleteSpace H] in
theorem weak_orbit {x y v z : H} (ha : ∀ v z, K v z → ⟪x,z⟫ = ⟪y,v⟫)
    (hv : K v z) (t : ℝ) :
    HasDerivAt (fun r => ⟪U r x,v⟫) (Complex.I * ⟪U t y,v⟫) t := by
  obtain ⟨hm,dh⟩ := hU.domain hv (-t)
  have dr : HasDerivAt (fun r => U (-r) v) (Complex.I • U (-t) z) t := by
    simpa only [neg_smul,one_smul,neg_neg] using dh.scomp t (hasDerivAt_id' t).neg
  simp_rw [pair_flip hU]
  simpa only [inner_smul_right,inner_zero_left,add_zero,ha _ _ hm] using
    (hasDerivAt_const t x).inner ℂ dr

/-- Equality with the adjoint graph by a weak-orbit argument. The free
strongly continuous unitary group is given; its generator need not be
postulated self-adjoint. -/
theorem selfadjoint : AdjGraph K := by
  intro x y
  refine ⟨fun hx _ _ hv => symmetric_graph hU hx hv,fun ha => ?_⟩
  let F := fun t => x + ∫ u in (0:ℝ)..t, -Complex.I • U u y
  have hd (t : ℝ) : HasDerivAt F (-Complex.I • U t y) t :=
    (primitive_deriv ((hU.strong y).const_smul (-Complex.I)) t).const_add x
  have weak (v : H) (hv : ∃ z, K v z) (t : ℝ) : ⟪U t x - F t,v⟫ = 0 := by
    obtain ⟨_,hz⟩ := hv
    have de (s : ℝ) : HasDerivAt (fun r => ⟪U r x - F r,v⟫) 0 s := by
      simp_rw [inner_sub_left]
      have dd := (hd s).inner ℂ (hasDerivAt_const s v)
      simpa only [inner_zero_right,zero_add,inner_smul_left,map_neg,Complex.conj_I,
        neg_neg,sub_self] using (weak_orbit hU ha hz s).sub dd
    have hc := is_const_of_deriv_eq_zero
      (fun r => (de r).differentiableAt) (fun r => (de r).deriv) t 0
    simpa only [F,hU.zero,intervalIntegral.integral_same,add_zero,sub_self,
      inner_zero_left] using hc
  have he (t : ℝ) : U t x = F t := by
    obtain ⟨v,hv,hlim⟩ := mem_closure_iff_seq_limit.mp (dense_domain hU (U t x - F t))
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    refine tendsto_nhds_unique (((innerSL ℂ (U t x - F t)).continuous.tendsto _).comp hlim) ?_
    exact tendsto_const_nhds.congr (fun n => (weak (v n) (hv n) t).symm)
  rw [hU.generator]
  simp_rw [he]
  simpa only [hU.zero] using hd 0

theorem unique_group {W : ℝ → H ≃ₗᵢ[ℂ] H} (hW : Autonomous K W) :
    U = W := hU.unique (selfadjoint hU) (dense_domain hU) hW

variable (V : H →L[ℂ] H) (hs : ∀ x y, ⟪x,V y⟫ = ⟪V x,y⟫)
include hs

theorem perturbed_unique : ∃! G, Autonomous (fun x y => K x (y - V x)) G :=
  ⟨_, perturbed_autonomous hU V hs,
     fun _ h => unique_group h (perturbed_autonomous hU V hs)⟩

theorem perturbed_selfadjoint : AdjGraph (fun x y => K x (y - V x)) :=
  selfadjoint (perturbed_autonomous hU V hs)

#print axioms average_mem
#print axioms dense_domain
#print axioms pair_flip
#print axioms symmetric_graph
#print axioms weak_orbit
#print axioms selfadjoint
#print axioms unique_group
#print axioms perturbed_unique
#print axioms perturbed_selfadjoint
end Detector.General.Affine
