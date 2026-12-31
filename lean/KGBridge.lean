import Kirchhoff
import FLocalCCR

/-! The two outstanding analytic identities are explicit hypotheses.
    The closure, support, uniqueness and C*-algebra steps do not assume
    any extra axiom. -/
open Filter Topology MeasureTheory
noncomputable section
namespace Detector.Shell

variable {o : ST} {r : ℝ}

theorem kirchhoff_spatial {d : ℝ} {f : Test} (hf : InDiamond o r f)
    (hd : |d| = 1) (t : ℝ) (v : Space)
    (hv : r + |t-o 0| ≤ ‖v - spatial o‖) : kirchhoff d f (event t v) = 0 := by
  apply mul_eq_zero_of_right
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  apply mul_eq_zero_of_right
  apply integral_eq_zero_of_ae
  filter_upwards [area_support] with u hu
  change f _ = 0
  by_contra hn
  have hm := hf _ hn
  have hv' : spatial (event t v + event (d*s) (s • u)) = v + s • u := by
    ext i
    change (event t v + event (d*s) (s • u)) i.succ = (v + s • u) i
    rw [PiLp.add_apply,event_next,event_next,PiLp.add_apply]
  rw [PiLp.add_apply,event_zero,event_zero,hv'] at hm
  have hb := abs_sub_le (t + d*s) (o 0) t
  rw [add_sub_cancel_left,abs_mul,hd,one_mul,abs_of_pos hs,abs_sub_comm (o 0)] at hb
  have hn' := norm_sub_le (v+s • u-spatial o) (s • u)
  rw [show v+s • u-spatial o-s • u = v-spatial o by abel,norm_smul,hu,
    mul_one,Real.norm_eq_abs,abs_of_pos hs] at hn'
  linarith

/-- The unnormalized signed slice uses the positive-time part minus
    the negative-time part. Our Fourier convention has exponent -2πi. -/
def signedSlice (f : Test) (t : ℝ) (v : Space) : ℂ :=
  ((4 * Real.pi : ℝ) : ℂ) * (advanced f (event t v) - retarded f (event t v))

theorem slice_regular {f : Test} (hf : InDiamond o r f) (t : ℝ) :
    Continuous (signedSlice f t) ∧ Integrable (signedSlice f t) := by
  have h (d : ℝ) (hd : |d| = 1) : Continuous (fun v => kirchhoff d f (event t v)) :=
    (kirchhoff_smooth hf hd).continuous.comp (event_continuous continuous_const continuous_id)
  have hc : Continuous (signedSlice f t) :=
    continuous_const.mul ((h 1 (by simp)).sub (h (-1) (by simp)))
  refine ⟨hc,hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (spatial o) (r + |t-o 0|)) ?_)⟩
  intro v hv
  rw [Metric.mem_closedBall,dist_eq_norm]
  by_contra! hlt
  apply hv
  rw [signedSlice,advanced,retarded,kirchhoff_spatial hf (d := 1) (by norm_num) t v hlt.le,
    kirchhoff_spatial hf (d := -1) (by norm_num) t v hlt.le,sub_self,mul_zero]

/-- Formula still to be proved for the spherical average. This is stated
    for arbitrary local sources, not just for those vanishing on the cone. -/
def SliceFormula (o : ST) (r : ℝ) : Prop :=
  ∀ f : testD o r, ∀ t : ℝ, ∀ k : Space, k ≠ 0 →
    Real.fourierIntegral (signedSlice f.val t) k =
      (∫ y, (planeWave (y - event t 0) (event (-‖k‖) k) * f.val y -
        planeWave (y - event t 0) (event ‖k‖ k) * f.val y)) / (Complex.I * ‖k‖)

theorem retarded_eq_advanced (hs : SliceFormula o r) (f : testD o r)
    (hf : FullConeZero f.val) : retarded f.val = advanced f.val := by
  funext x
  have h := slice_regular f.property.1 (x 0)
  have he := signed_slice_uniqueness hf (event (x 0) 0) h.1 h.2 (hs f (x 0))
  have hz := congrFun he (spatial x)
  rw [signedSlice,event_spatial,Pi.zero_apply] at hz
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
    (Complex.ofReal_ne_zero.mpr (by positivity)))).symm

theorem local_candidate (hs : SliceFormula o r) (f : testD o r)
    (hf : FullConeZero f.val) : ∃ g : testD o r, ⇑g.val = retarded f.val :=
  retarded_local f.property (retarded_eq_advanced hs f hf)

#print axioms kirchhoff_spatial
#print axioms slice_regular
#print axioms retarded_eq_advanced
#print axioms local_candidate


theorem kirchhoff_kg {o : ST} {r d : ℝ} (f g : testD o r) (hd : |d| = 1)
    (hg : ⇑g.val = kirchhoff d f.val) :
    ⇑(kg g.val) = kirchhoff d (kg f.val) := by
  funext x
  let R := |x 0 - o 0| + |r| + 1
  have hR : 0 < R := by unfold R; positivity
  let ν : Measure (ℝ × Space) := (volume.restrict (Set.Ioc 0 R)).prod area
  let v : ℝ × Space → ST := fun z => event (d*z.1) (z.1 • z.2)
  have hv : Continuous v := event_continuous (continuous_const.mul continuous_fst)
    (continuous_fst.smul continuous_snd)
  have hi : Integrable Prod.fst ν := by
    have ht : Integrable (fun t : ℝ => t) (volume.restrict (Set.Ioc 0 R)) :=
      continuous_id.integrableOn_Ioc
    simpa only [mul_one] using ht.mul_prod (integrable_const (μ := area) (1 : ℝ))
  let c := (((4 * Real.pi : ℝ) : ℂ))⁻¹
  let A : Test →+ ST → ℂ := AddMonoidHom.mk'
    (fun q y => c * ∫ z, z.1 • q (y + v z) ∂ν) (by
      intro a b
      funext y
      simp only [SchwartzMap.add_apply,smul_add,Pi.add_apply,
        integral_add (shift_integrable continuous_fst hv hi a y)
          (shift_integrable continuous_fst hv hi b y),mul_add])
  have he (q : Test) (hq : InDiamond o r q) : kirchhoff d q =ᶠ[𝓝 x] A q := by
    have hc : Continuous (fun y : ST => |y 0 - o 0| + r) :=
      ((time_cont 0).sub continuous_const).abs.add continuous_const
    have hx : |x 0 - o 0| + r < R := by unfold R; linarith [le_abs_self r]
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    change kirchhoff d q y = c * ∫ z, z.1 • q (y + v z) ∂ν
    rw [kirchhoff_cutoff hq hd hR hy]
    unfold ν
    rw [integral_prod _ (shift_integrable continuous_fst hv hi q y)]
    simp only [v,c,Complex.real_smul,integral_const_mul]
  have hD (j : Fin 4) {q p : Test} (h : ⇑p =ᶠ[𝓝 x] A q) :
      ⇑(derivAt j p) =ᶠ[𝓝 x] A (derivAt j q) := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    change (fderiv ℝ (⇑p) y) (EuclideanSpace.single j 1) = _
    rw [hy]
    have hz : HasFDerivAt (A q) _ y := (shift_deriv continuous_fst hv hi q y).const_mul c
    rw [hz.fderiv,ContinuousLinearMap.smul_apply,ContinuousLinearMap.integral_apply
      (shift_integrable continuous_fst hv hi (SchwartzMap.fderivCLM ℝ q) y)]
    rfl
  have h₀ : ⇑g.val =ᶠ[𝓝 x] A f.val := hg ▸ he f.val f.property.1
  have hh (j : Fin 4) := (hD j (hD j h₀)).eq_of_nhds
  rw [(he (kg f.val) (kg_local f.property).1).eq_of_nhds]
  simp only [kg,Fin.sum_univ_three,SchwartzMap.sub_apply,SchwartzMap.add_apply,
    map_sub,map_add,Pi.sub_apply,Pi.add_apply,hh]

theorem retarded_kg {o : ST} {r : ℝ} (f g : testD o r)
    (hg : ⇑g.val = retarded f.val) : ⇑(kg g.val) = retarded (kg f.val) :=
  kirchhoff_kg f g (d := -1) (by norm_num) hg

#print axioms retarded_kg


/-- The remaining spherical fundamental-solution identity. -/
def RetardedInverse (o : ST) (r : ℝ) : Prop :=
  ∀ f : testD o r, retarded (kg f.val) = ⇑f.val

theorem division_from_kirchhoff (hs : SliceFormula o r) (hi : RetardedInverse o r) :
    DiamondDivision o r := by
  intro f hf
  obtain ⟨g,hg⟩ := local_candidate hs f hf
  refine ⟨g.val,g.property.2,g.property.1,?_⟩
  exact DFunLike.coe_injective ((retarded_kg f g hg).trans (hi f))

/-- Conditional intrinsic statement, with the two analytic inputs displayed
    and both choices of global algebra covered. -/
theorem intrinsic_from_kirchhoff {T : ℝ} (hT : 0 < T) (hr : 0 < r) (ht : 2*r < T)
    (hs : SliceFormula o r) (hi : RetardedInverse o r) :
    localIdeal o r = coneIdeal o r ∧ LocalExact T o r ∧
    Weyl.Cocycle.Embeds (localCCR hT o r) (globalCCR hT) (place T o r).toAddMonoidHom ∧
    Weyl.Cocycle.Embeds (localCCR hT o r) (globalRed hT) (kgToRed hT o r).toAddMonoidHom := by
  have hd := division_from_kirchhoff hs hi
  exact ⟨(division_iff hr o).mp hd,division_exact hT hr ht hd,kg_faithful hT hr ht hd,
    (kg_to_reduced_iff hT hr ht o).mpr hd⟩

#print axioms division_from_kirchhoff
#print axioms intrinsic_from_kirchhoff

end Detector.Shell
end
