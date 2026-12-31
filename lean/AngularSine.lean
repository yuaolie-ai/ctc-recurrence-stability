import WaveSlice

/-! Three-dimensional angular integration via disks and radial rays. -/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Detector.Shell

namespace AngularIntegral

abbrev Disk := EuclideanSpace ℝ (Fin 2)

def split3 : Space ≃ᵐ ℝ × Disk :=
  (EuclideanSpace.measurableEquiv (Fin 3)).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (EuclideanSpace.measurableEquiv (Fin 2)).symm))

theorem split_preserves : MeasurePreserving split3 := by
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)).symm).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
      (EuclideanSpace.volume_preserving_measurableEquiv (Fin 3)))

theorem split_fst (x : Space) : (split3 x).1 = x 0 := rfl
theorem split_snd (x : Space) (i : Fin 2) : (split3 x).2 i = x i.succ := by
  change x ((0 : Fin 3).succAbove i) = x i.succ
  rw [Fin.succAbove_zero]

theorem split_norm (x : Space) : ‖x‖^2 = (split3 x).1^2 + ‖(split3 x).2‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ,split_fst]
  simp only [split_snd,Real.norm_eq_abs,sq_abs]

theorem split_mem (t : ℝ) (v : Disk) :
    split3.symm (t,v) ∈ ball ↔ v ∈ Metric.ball 0 (Real.sqrt (1-t^2)) := by
  have h := split_norm (split3.symm (t,v))
  rw [MeasurableEquiv.apply_symm_apply] at h
  dsimp only at h
  rw [ball,Metric.mem_ball,Metric.mem_ball,dist_zero_right,dist_zero_right,
    Real.lt_sqrt (norm_nonneg _)]
  constructor <;> intro hs <;> nlinarith [norm_nonneg (split3.symm (t,v))]

theorem ball_integrable {F : ℝ → ℂ} (hc : Continuous F) :
    Integrable (ball.indicator (fun x : Space => F (x 0))) := by
  have hp : Continuous (fun x : Space => x 0) := by fun_prop
  exact ((hc.comp hp).continuousOn.integrableOn_compact
    (isCompact_closedBall (0:Space) 1)).mono_set Metric.ball_subset_closedBall |>.integrable_indicator
      measurableSet_ball

theorem disk_section {F : ℝ → ℂ} (t : ℝ) :
    (∫ v : Disk, ball.indicator (fun x : Space => F (x 0)) (split3.symm (t,v))) =
      (Set.Ioo (-1:ℝ) 1).indicator
        (fun y => (Real.pi : ℂ) * (1 - (y:ℂ)^2) * F y) t := by
  have he : (fun v : Disk => ball.indicator (fun x : Space => F (x 0)) (split3.symm (t,v))) =
      (Metric.ball (0:Disk) (Real.sqrt (1-t^2))).indicator (fun _ => F t) := by
    funext v
    by_cases hv : v ∈ Metric.ball (0:Disk) (Real.sqrt (1-t^2))
    · rw [Set.indicator_of_mem hv,Set.indicator_of_mem ((split_mem t v).mpr hv),
        ← split_fst (split3.symm (t,v)),MeasurableEquiv.apply_symm_apply]
    · rw [Set.indicator_of_not_mem hv,Set.indicator_of_not_mem (mt (split_mem t v).mp hv)]
  rw [he,integral_indicator measurableSet_ball,setIntegral_const,measureReal_def,
    EuclideanSpace.volume_ball_fin_two,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _),ENNReal.toReal_ofReal Real.pi_pos.le]
  by_cases ht : t ∈ Set.Ioo (-1:ℝ) 1
  · rw [Set.indicator_of_mem ht, Real.sq_sqrt (by nlinarith [ht.1,ht.2]), Complex.real_smul]
    push_cast
    ring
  · have hn : 1-t^2 ≤ 0 := by
      simp only [Set.mem_Ioo,not_and_or,not_lt] at ht
      rcases ht with h|h <;> nlinarith
    simp [Set.indicator_of_not_mem ht,Real.sqrt_eq_zero_of_nonpos hn]

/-- At height t, the disk has area π(1−t²). -/
theorem ball_disk {F : ℝ → ℂ} (hc : Continuous F) :
    (∫ x in ball, F (x 0)) =
      ∫ t in (-1:ℝ)..1, (Real.pi : ℂ) * (1 - (t:ℂ)^2) * F t := by
  have hm := split_preserves.symm
  have hi := (hm.integrable_comp_emb split3.symm.measurableEmbedding).mpr (ball_integrable hc)
  rw [← integral_indicator (show MeasurableSet ball from measurableSet_ball),
    ← hm.integral_comp split3.symm.measurableEmbedding,
    intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
  refine (integral_prod _ hi).trans ?_
  exact integral_congr_ae (Eventually.of_forall fun t => disk_section t)


def polarBall (F : ℝ → ℂ) (z : Sphere × Rad) :=
  ball.indicator (fun x : Space => F (x 0)) (z.2.val • z.1.val)

/-- Decompose the ball into rays with the Haar polar measure. -/
theorem ball_ray {F : ℝ → ℂ} (hc : Continuous F) :
    (∫ x in ball, F (x 0)) = ∫ u : Sphere, (∫ r : Rad, polarBall F (u,r) ∂measureR) ∂surface := by
  let H := ball.indicator (fun x : Space => F (x 0))
  let Z := ({0}ᶜ : Set Space)
  have hm := (volume : Measure Space).measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ Space = 3 by simp [Space]] at hm
  have hc' : Integrable (H ∘ (Subtype.val : Z → Space))
      ((volume : Measure Space).comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp
      ((ball_integrable hc).integrableOn)
  have he : polarBall F ∘ homeomorphUnitSphereProd Space = H ∘ (Subtype.val : Z → Space) := by
    funext k
    change H ((homeomorphUnitSphereProd Space).symm (homeomorphUnitSphereProd Space k)).val = H k.val
    rw [Homeomorph.symm_apply_apply]
  have hi : Integrable (polarBall F) (surface.prod measureR) :=
    (hm.integrable_comp_emb (Homeomorph.measurableEmbedding _)).mp (he.symm ▸ hc')
  have he' := hm.integral_comp (Homeomorph.measurableEmbedding _) (polarBall F)
  rw [← integral_prod _ hi]
  refine Eq.trans ?_ he'
  change _ = ∫ x : Z, (polarBall F ∘ homeomorphUnitSphereProd Space) x
    ∂((volume : Measure Space).comap Subtype.val)
  rw [he]
  change _ = ∫ x : Z, H x.val ∂((volume : Measure Space).comap Subtype.val)
  rw [integral_subtype_comap (measurableSet_singleton _).compl H,restrict_compl_singleton]
  exact (integral_indicator (show MeasurableSet ball from measurableSet_ball)).symm

theorem polar_radial (F : ℝ → ℂ) (u : Sphere) :
    (∫ r : Rad, polarBall F (u,r) ∂measureR) =
      ∫ r in (0:ℝ)..1, (r:ℂ)^2 * F (r * u.val 0) := by
  let L := (Set.Iio (1:ℝ)).indicator (fun r => (r:ℂ)^2 * F (r * u.val 0))
  have h (r : Rad) : (r.val^2 : ℝ) • polarBall F (u,r) = L r.val := by
    have hr : 0 < r.val := r.property
    have hb : r.val • u.val ∈ ball ↔ r.val < 1 := by
      rw [ball,Metric.mem_ball,dist_zero_right,norm_smul,
        mem_sphere_zero_iff_norm.mp u.property,Real.norm_eq_abs,abs_of_pos hr,mul_one]
    by_cases hlt : r.val < 1
    · simp only [polarBall, L]
      rw [Set.indicator_of_mem (hb.mpr hlt),
        Set.indicator_of_mem (show r.val ∈ Set.Iio (1:ℝ) from hlt),PiLp.smul_apply,
        smul_eq_mul,Complex.real_smul,Complex.ofReal_pow]
    · simp only [polarBall, L]
      rw [Set.indicator_of_not_mem (mt hb.mp hlt),
        Set.indicator_of_not_mem (show r.val ∉ Set.Iio (1:ℝ) from hlt),smul_zero]
  rw [measureR,Measure.volumeIoiPow,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), h]
  rw [integral_subtype_comap measurableSet_Ioi L,
    intervalIntegral.integral_of_le (by norm_num),integral_Ioc_eq_integral_Ioo]
  unfold L
  rw [setIntegral_indicator measurableSet_Iio,Set.Ioi_inter_Iio]

def expo (a t : ℝ) : ℂ := Complex.exp ((a:ℂ)*Complex.I*t)
/-- The radial primitive of r² aux(a,rt) is r³ exp(i a r t). -/
def aux (a t : ℝ) : ℂ := (3 + (a:ℂ)*Complex.I*t) * expo a t

theorem aux_cont (a : ℝ) : Continuous (aux a) := by unfold aux expo; fun_prop

theorem expo_deriv (a x : ℝ) :
    HasDerivAt (expo a) (expo a x * (a*Complex.I)) x := by
  have h : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := by
    simpa using (hasDerivAt_id' x).ofReal_comp
  simpa [expo] using (h.const_mul ((a:ℂ)*Complex.I)).cexp

theorem ray_eval (a t : ℝ) :
    (∫ r in (0:ℝ)..1, (r:ℂ)^2 * aux a (r * t)) = expo a t := by
  let G := fun r : ℝ => (r:ℂ)^3 * expo a (r*t)
  have h (x : ℝ) : HasDerivAt G ((x:ℂ)^2 * aux a (x*t)) x := by
    have h2 := (expo_deriv a (x*t)).scomp x ((hasDerivAt_id' x).mul_const t)
    have h3 : HasDerivAt (fun r : ℝ => (r:ℂ)^3) (3*(x:ℂ)^2) x := by
      simpa using ((hasDerivAt_id' x).pow 3).ofReal_comp
    convert h3.mul h2 using 1
    rw [Complex.real_smul,aux,Function.comp_apply]
    push_cast
    ring
  have hi : Continuous (fun r : ℝ => (r:ℂ)^2 * aux a (r*t)) := by unfold aux expo; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) (hi.intervalIntegrable _ _)]
  simp [G]


theorem disk_eval (a : ℝ) (ha : 0 < a) :
    (∫ t in (-1:ℝ)..1, (Real.pi : ℂ) * (1 - (t:ℂ)^2) * aux a t) =
      4 * Real.pi * ((Real.sin a : ℂ)/(a:ℂ)) := by
  let b := (a:ℂ)*Complex.I
  have ha' : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hb : b ≠ 0 := mul_ne_zero ha' Complex.I_ne_zero
  let G := fun t : ℝ => (Real.pi:ℂ) * (((t:ℂ) - (t:ℂ)^3 + 2/b) * expo a t)
  have h (t : ℝ) : HasDerivAt G ((Real.pi:ℂ) * (1 - (t:ℂ)^2) * aux a t) t := by
    have ht : HasDerivAt (fun r : ℝ => (r:ℂ)) 1 t := by
      simpa using (hasDerivAt_id' t).ofReal_comp
    have h3 : HasDerivAt (fun r : ℝ => (r:ℂ)^3) (3*(t:ℂ)^2) t := by
      simpa using ((hasDerivAt_id' t).pow 3).ofReal_comp
    convert ((((ht.sub h3).add_const (2/b)).mul (expo_deriv a t)).const_mul
      (Real.pi:ℂ)) using 1
    rw [aux]
    unfold b
    field_simp
    ring
  have hi : Continuous (fun t : ℝ => (Real.pi:ℂ) * (1 - (t:ℂ)^2) * aux a t) := by
    unfold aux expo; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) (hi.intervalIntegrable _ _)]
  simp only [G,expo,b,Complex.ofReal_one,Complex.ofReal_neg,mul_one,mul_neg,
    ← neg_mul,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_sin]
  field_simp
  ring

theorem axial (a : ℝ) (ha : 0 < a) :
    (∫ u : Space, expo a (u 0) ∂area) = 4 * Real.pi * ((Real.sin a : ℂ)/(a:ℂ)) := by
  have hc : Continuous (fun u : Space => expo a (u 0)) := by unfold expo; fun_prop
  rw [← disk_eval a ha, ← ball_disk (aux_cont a),ball_ray (aux_cont a),
    ← area_polar, integral_map measurable_subtype_coe.aemeasurable hc.aestronglyMeasurable]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  exact ((polar_radial (aux a) u).trans (ray_eval a (u.val 0))).symm

theorem rotate_axis (k : Space) (hk : k ≠ 0) :
    ∃ U : Space ≃ₗᵢ[ℝ] Space, ∀ u, inner (𝕜 := ℝ) (U u) k = ‖k‖ * u 0 := by
  let e : Space := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  let w := ‖k‖⁻¹ • k
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk)]
  let U := (Submodule.span ℝ {e-w})ᗮ.reflection
  have hu : U e = w := Submodule.reflection_sub (he.trans hw.symm)
  have hk' : ‖k‖ • U e = k := by rw [hu]; exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hk) _
  refine ⟨U,fun u => ?_⟩
  calc
    _ = inner (𝕜 := ℝ) (U u) (‖k‖ • U e) := by rw [hk']
    _ = _ := by rw [real_inner_smul_right, U.inner_map_map]; simp [e]

end AngularIntegral
open AngularIntegral

/-- The sphere integral uses area mass 4π and the Fourier convention with 2π. -/
theorem angular_sine : AngularSine := by
  intro s hs k hk
  obtain ⟨U,hu⟩ := rotate_axis k hk
  let a := 2 * Real.pi * ‖k‖ * s
  have ha : 0 < a := by unfold a; positivity
  let L := fun u : Space => Complex.exp (((2*Real.pi*inner (𝕜 := ℝ) (s • u) k : ℝ):ℂ) * Complex.I)
  have hc : Continuous L := by unfold L; fun_prop
  have he : (∫ u, L u ∂area) = (∫ u : Space, expo a (u 0) ∂area) := by
    conv_lhs => rw [← area_invariant U,integral_map U.continuous.aemeasurable hc.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only [L,expo,a]
    rw [real_inner_smul_left,hu]
    push_cast
    ring_nf
  change (s:ℂ) * (∫ u, L u ∂area) = _
  rw [he,axial a ha]
  unfold sineKernel a
  have hs' : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat]
  have hp' : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hk' : (‖k‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
  field_simp [hp',hk',hs']
  ring

#print axioms AngularIntegral.ball_disk
#print axioms AngularIntegral.ball_ray
#print axioms AngularIntegral.axial
#print axioms angular_sine

end Detector.Shell
end
