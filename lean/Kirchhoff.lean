import KGQuotient

/-! Explicit advanced and retarded candidates for the local division problem. -/
open Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace Detector.Shell

def kirchhoff (d : ℝ) (f : Test) (x : ST) : ℂ :=
  (((4 * Real.pi : ℝ) : ℂ))⁻¹ * ∫ s in Set.Ioi (0 : ℝ), (s : ℂ) *
    ∫ u, f (x + event (d*s) (s • u)) ∂area

def retarded := kirchhoff (-1)
def advanced := kirchhoff 1

theorem kirchhoff_real {f : Test} (hf : RealTest f) (d : ℝ) (x : ST) :
    conj (kirchhoff d f x) = kirchhoff d f x := by
  unfold RealTest at hf
  simp only [kirchhoff,map_mul,map_inv₀,Complex.conj_ofReal,← integral_conj,hf]

theorem kirchhoff_out {o x : ST} {r d : ℝ} {f : Test} (hf : InDiamond o r f)
    (hx : r ≤ |x 0 - o 0| + ‖spatial x - spatial o‖)
    (hd : ∀ s : ℝ, 0 < s → |x 0 + d*s - o 0| = |x 0 - o 0| + s) :
    kirchhoff d f x = 0 := by
  apply mul_eq_zero_of_right
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  apply mul_eq_zero_of_right
  apply integral_eq_zero_of_ae
  filter_upwards [area_support] with u hu
  change f _ = 0
  by_contra hn
  have hm := hf _ hn
  have he : spatial (x + event (d*s) (s • u)) - spatial o - s • u =
      spatial x - spatial o := by
    have ha : spatial (x + event (d*s) (s • u)) = spatial x + s • u := by
      ext i
      change (x + event (d*s) (s • u)) i.succ = (spatial x + s • u) i
      rw [PiLp.add_apply,event_next,PiLp.add_apply]
      rfl
    rw [ha]
    abel
  have hb := norm_sub_le (spatial (x + event (d*s) (s • u)) - spatial o) (s • u)
  rw [he,norm_smul,hu,mul_one,Real.norm_eq_abs,abs_of_pos hs] at hb
  rw [PiLp.add_apply,event_zero,hd s hs] at hm
  linarith

theorem kirchhoff_diamond {o : ST} {r : ℝ} {f : Test} (hf : InDiamond o r f)
    (heq : retarded f = advanced f) (x : ST) (hx : retarded f x ≠ 0) :
    |x 0 - o 0| + ‖spatial x - spatial o‖ < r := by
  apply lt_of_not_ge
  intro h
  apply hx
  rcases le_total (x 0 - o 0) 0 with h₁ | h₁
  · apply kirchhoff_out (d := -1) hf h
    intro s hs
    rw [abs_of_nonpos h₁,abs_of_nonpos (by linarith)]
    ring
  · rw [heq]
    apply kirchhoff_out (d := 1) hf h
    intro s hs
    rw [abs_of_nonneg h₁,abs_of_nonneg (by linarith)]
    ring

#print axioms kirchhoff_diamond
#print axioms kirchhoff_real

theorem event_continuous {X : Type} [TopologicalSpace X] {t : X → ℝ} {v : X → Space}
    (ht : Continuous t) (hv : Continuous v) : Continuous (fun z => event (t z) (v z)) :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.continuous.comp
    (Continuous.finCons («π» := fun _ : Fin 4 => ℝ) ht
      ((PiLp.continuousLinearEquiv (ι := Fin 3) 2 ℝ _).continuous.comp hv))

theorem kirchhoff_angular (f : Test) (d s : ℝ) (x : ST) :
    Integrable (fun u => f (x + event (d*s) (s • u))) area :=
  (integrable_const (SchwartzMap.seminorm ℝ 0 0 f)).mono'
    (f.continuous.comp (continuous_const.add (event_continuous continuous_const
      (continuous_const.smul continuous_id)))).aestronglyMeasurable
    (Eventually.of_forall fun _ => f.norm_le_seminorm ℝ _)

theorem kirchhoff_radial {o : ST} {r d : ℝ} {f : Test} (hf : InDiamond o r f)
    (hd : |d| = 1) (x : ST) :
    IntegrableOn (fun s : ℝ => (s : ℂ) * ∫ u, f (x + event (d*s) (s • u)) ∂area)
      (Set.Ioi 0) volume := by
  have ha : Continuous (fun s : ℝ => ∫ u, f (x + event (d*s) (s • u)) ∂area) :=
    continuous_of_dominated (fun s => (kirchhoff_angular f d s x).aestronglyMeasurable)
      (fun _ => Eventually.of_forall fun _ => f.norm_le_seminorm ℝ _)
      (integrable_const (SchwartzMap.seminorm ℝ 0 0 f))
      (Eventually.of_forall fun u => f.continuous.comp (continuous_const.add
        (event_continuous (continuous_const.mul continuous_id) (continuous_id.smul continuous_const))))
  apply ((Complex.continuous_ofReal.mul ha).integrableOn_Icc
    (a := 0) (b := |x 0 - o 0| + r)).of_forall_diff_eq_zero measurableSet_Ioi
  rintro s ⟨hs,hh⟩
  apply mul_eq_zero_of_right
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun u => ?_
  change f _ = 0
  by_contra hn
  have hm := hf _ hn
  rw [PiLp.add_apply,event_zero] at hm
  have hb := abs_sub_le (x 0 + d*s) (o 0) (x 0)
  rw [add_sub_cancel_left,abs_mul,hd,one_mul,abs_of_pos hs,abs_sub_comm (o 0)] at hb
  exact hh ⟨le_of_lt hs,by linarith [norm_nonneg (spatial (x + event (d*s) (s • u)) - spatial o)]⟩

#print axioms kirchhoff_radial


open scoped ContDiff

theorem diamond_compact {o : ST} {r : ℝ} {g : ST → ℂ}
    (hg : ∀ x, g x ≠ 0 → |x 0 - o 0| + ‖spatial x - spatial o‖ < r) :
    HasCompactSupport g := by
  apply HasCompactSupport.of_support_subset_isCompact
    (((isCompact_closedBall (o 0) r).prod (isCompact_closedBall (spatial o) r)).image
      (event_continuous continuous_fst continuous_snd))
  intro x hx
  have h := hg x hx
  refine ⟨(x 0,spatial x),⟨?_,?_⟩,event_spatial x⟩
  · change x 0 ∈ Metric.closedBall (o 0) r
    rw [Metric.mem_closedBall,Real.dist_eq]
    linarith [norm_nonneg (spatial x - spatial o)]
  · change spatial x ∈ Metric.closedBall (spatial o) r
    rw [Metric.mem_closedBall,dist_eq_norm]
    linarith [abs_nonneg (x 0 - o 0)]

def testOfCompact (g : ST → ℂ) (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) : Test where
  toFun := g
  smooth' := hs
  decay' := by
    intro k n
    have hcc : HasCompactSupport (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n g x‖) :=
      (hc.iteratedFDeriv (𝕜 := ℝ) n).norm.mul_left
    obtain ⟨C,hC⟩ := hcc.exists_bound_of_continuous ((continuous_norm.pow k).mul
      (hs.continuous_iteratedFDeriv (m := n) (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).norm)
    exact ⟨C, fun x => (le_abs_self _).trans (hC x)⟩

theorem testOfDiamond {o : ST} {r : ℝ} {g : ST → ℂ} (hs : ContDiff ℝ ∞ g)
    (hg : ∀ x, g x ≠ 0 → |x 0 - o 0| + ‖spatial x - spatial o‖ < r)
    (hr : ∀ x, conj (g x) = g x) :
    ∃ h : localRealTests o r, ⇑h.val = g :=
  ⟨⟨testOfCompact g hs (diamond_compact hg), hg, hr⟩,rfl⟩

#print axioms diamond_compact
#print axioms testOfDiamond


section
variable {X : Type} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {ν : Measure X} {w : X → ℝ} {v : X → ST}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem shift_integrable (hw : Continuous w) (hv : Continuous v) (hi : Integrable w ν)
    (g : SchwartzMap ST E) (x : ST) :
    Integrable (fun z => w z • g (x + v z)) ν := by
  apply (hi.norm.mul_const (SchwartzMap.seminorm ℝ 0 0 g)).mono'
    (hw.smul (g.continuous.comp (continuous_const.add hv))).aestronglyMeasurable
  refine Eventually.of_forall fun z => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (g.norm_le_seminorm ℝ _) (norm_nonneg _)

theorem shift_deriv (hw : Continuous w) (hv : Continuous v) (hi : Integrable w ν)
    (g : SchwartzMap ST E) (x : ST) :
    HasFDerivAt (fun y : ST => ∫ z, w z • g (y + v z) ∂ν)
      (∫ z, w z • SchwartzMap.fderivCLM ℝ g (x + v z) ∂ν) x := by
  let dg := SchwartzMap.fderivCLM ℝ g
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun y z => w z • dg (y + v z))
    (show (0:ℝ) < 1 by norm_num)
    (Eventually.of_forall fun y => (shift_integrable hw hv hi g y).1)
    (shift_integrable hw hv hi g x) (shift_integrable hw hv hi dg x).1 ?_
    (hi.norm.mul_const (SchwartzMap.seminorm ℝ 0 0 dg)) ?_
  · refine Eventually.of_forall fun z y _ => ?_
    change ‖w z • dg (y + v z)‖ ≤ _
    exact (norm_smul_le (w z) (dg (y + v z))).trans
      (mul_le_mul_of_nonneg_left (dg.norm_le_seminorm ℝ (y + v z)) (norm_nonneg (w z)))
  · refine Eventually.of_forall fun z y _ => ?_
    have hm : HasFDerivAt (fun a : ST => a + v z) (ContinuousLinearMap.id ℝ ST) y :=
      (hasFDerivAt_id (𝕜 := ℝ) y).add_const (v z)
    exact ((g.differentiable (y + v z)).hasFDerivAt.comp y hm).const_smul (w z)

theorem shift_contDiff (hw : Continuous w) (hv : Continuous v) (hi : Integrable w ν)
    (g : SchwartzMap ST E) (n : ℕ) :
    ContDiff ℝ n (fun y : ST => ∫ z, w z • g (y + v z) ∂ν) := by
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact (show Differentiable ℝ _ from fun y =>
      (shift_deriv hw hv hi g y).differentiableAt).continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun y => (shift_deriv hw hv hi g y).differentiableAt, by simp, ?_⟩
    rw [funext fun y => (shift_deriv hw hv hi g y).fderiv]
    exact ih (SchwartzMap.fderivCLM ℝ g)
end
#print axioms shift_contDiff

theorem kirchhoff_cutoff {o x : ST} {r d R : ℝ} {f : Test} (hf : InDiamond o r f)
    (hd : |d| = 1) (hR : 0 < R) (hx : |x 0 - o 0| + r < R) :
    kirchhoff d f x = (((4 * Real.pi : ℝ) : ℂ))⁻¹ *
      ∫ s in Set.Ioc (0 : ℝ) R, (s : ℂ) * ∫ u, f (x + event (d*s) (s • u)) ∂area := by
  unfold kirchhoff
  congr 1
  symm
  rw [← Set.Iic_inter_Ioi,← Measure.restrict_restrict measurableSet_Iic]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro s hs
  have hs' : R < s := lt_of_not_ge hs
  apply mul_eq_zero_of_right
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun u => ?_
  change f _ = 0
  by_contra hn
  have hm := hf _ hn
  rw [PiLp.add_apply,event_zero] at hm
  have hb := abs_sub_le (x 0 + d*s) (o 0) (x 0)
  rw [add_sub_cancel_left,abs_mul,hd,one_mul,abs_of_pos (hR.trans hs'),abs_sub_comm (o 0)] at hb
  linarith [norm_nonneg (spatial (x + event (d*s) (s • u)) - spatial o)]


theorem kirchhoff_smooth {o : ST} {r d : ℝ} {f : Test} (hf : InDiamond o r f)
    (hd : |d| = 1) : ContDiff ℝ ∞ (kirchhoff d f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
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
  have hs : ContDiff ℝ ∞ (fun y : ST => (((4 * Real.pi : ℝ) : ℂ))⁻¹ *
      ∫ z, z.1 • f (y + v z) ∂ν) :=
    contDiff_const.mul (contDiff_infty.mpr (shift_contDiff continuous_fst hv hi f))
  apply hs.contDiffAt.congr_of_eventuallyEq
  have hc : Continuous (fun y : ST => |y 0 - o 0| + r) :=
    ((time_cont 0).sub continuous_const).abs.add continuous_const
  have hx : |x 0 - o 0| + r < R := by unfold R; linarith [le_abs_self r]
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  rw [kirchhoff_cutoff hf hd hR hy]
  unfold ν
  rw [integral_prod _ (shift_integrable continuous_fst hv hi f y)]
  simp only [v,Complex.real_smul,integral_const_mul]

theorem retarded_local {o : ST} {r : ℝ} {f : Test} (hf : f ∈ localTests o r)
    (heq : retarded f = advanced f) :
    ∃ h : localRealTests o r, ⇑h.val = retarded f :=
  testOfDiamond (kirchhoff_smooth hf.1 (d := -1) (by norm_num))
    (kirchhoff_diamond hf.1 heq) (kirchhoff_real hf.2 (-1))

#print axioms kirchhoff_smooth
#print axioms retarded_local


def planeWave (y k : ST) :=
  Complex.exp (((-2 * Real.pi * inner (𝕜 := ℝ) y k : ℝ):ℂ) * Complex.I)

theorem plane_integrable (f : Test) (x k : ST) :
    Integrable (fun y => planeWave (y-x) k * f y) := by
  refine f.integrable.norm.mono' ((show Continuous (fun y => planeWave (y-x) k * f y)
    from (show Continuous (fun y => planeWave (y-x) k) by unfold planeWave; fun_prop).mul
      f.continuous).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun y => by simp [planeWave,norm_mul,Complex.norm_exp,Complex.mul_re]

theorem full_cone_translated {f : Test} (hf : FullConeZero f) (x : ST)
    (ρ : ℝ) (u : Space) (hu : ‖u‖ = 1) :
    (∫ y, planeWave (y-x) (event (-ρ) (ρ • u)) * f y) = 0 := by
  have h := hf ρ u hu
  rw [SchwartzMap.fourierTransformCLM_apply,Real.fourierIntegral_eq'] at h
  let k := event (-ρ) (ρ • u)
  rw [← mul_zero (planeWave (-x) k), ← h, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change planeWave (y-x) k * f y = planeWave (-x) k * (planeWave y k * f y)
  rw [← mul_assoc,planeWave,planeWave,planeWave,← Complex.exp_add,inner_sub_left,inner_neg_left]
  push_cast
  ring_nf

theorem cone_signed_slice {f : Test} (hf : FullConeZero f) (x : ST) {k : Space}
    (hk : k ≠ 0) :
    (∫ y, (planeWave (y-x) (event (-‖k‖) k) * f y -
      planeWave (y-x) (event ‖k‖ k) * f y)) = 0 := by
  have hn := norm_ne_zero_iff.mpr hk
  have ha (s : ℝ) (hs : |s| = ‖k‖) : (∫ y, planeWave (y-x) (event (-s) k) * f y) = 0 := by
    have hs0 : s ≠ 0 := abs_ne_zero.mp (hs ▸ hn)
    have hu : ‖s⁻¹ • k‖ = 1 := by
      rw [norm_smul,norm_inv,Real.norm_eq_abs,hs,inv_mul_cancel₀ hn]
    simpa only [smul_inv_smul₀ hs0] using full_cone_translated hf x s (s⁻¹ • k) hu
  rw [integral_sub (plane_integrable f x _) (plane_integrable f x _),
    ha ‖k‖ (abs_of_nonneg (norm_nonneg _))]
  have hh := ha (-‖k‖) (by simp)
  rw [neg_neg] at hh
  rw [hh,sub_zero]

theorem signed_slice_uniqueness {f : Test} (hf : FullConeZero f) (x : ST)
    {D : Space → ℂ} (hc : Continuous D) (hi : Integrable D)
    (h : ∀ k : Space, k ≠ 0 → Real.fourierIntegral D k =
      (∫ y, (planeWave (y-x) (event (-‖k‖) k) * f y -
        planeWave (y-x) (event ‖k‖ k) * f y)) / (Complex.I * ‖k‖)) :
    D = 0 := by
  have hn : ∀ᵐ k : Space, k ≠ 0 := by rw [ae_iff]; simp
  have hz : Real.fourierIntegral D =ᵐ[volume] (0 : Space → ℂ) := by
    filter_upwards [hn] with k hk
    rw [h k hk,cone_signed_slice hf x hk,zero_div,Pi.zero_apply]
  have hd := hc.fourier_inversion hi ((integrable_zero _ _ _).congr hz.symm)
  rw [← hd]
  funext k
  apply integral_eq_zero_of_ae
  filter_upwards [hz] with v hv
  rw [hv,Pi.zero_apply,smul_zero]

#print axioms signed_slice_uniqueness

end Detector.Shell
end
