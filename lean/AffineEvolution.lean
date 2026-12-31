import UnitaryGraph
import Average

/-!
# Duhamel identity for an affine perturbation of an unbounded generator

Here K is the graph of the free Hamiltonian. Its domain is dense, but
no norm continuity of the free unitary group in time is required.
-/
open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace Interval
noncomputable section
set_option maxHeartbeats 1300000
namespace Detector.General.Affine
open Detector.Generator Detector.Instability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : H → H → Prop} {G : P → ℝ → H ≃ₗᵢ[ℂ] H} {J : P →L[ℝ] (H →L[ℂ] H)}


/-- Moving-frame derivative. The operator family is merely strongly
continuous. To compute the derivative at t we freeze the co-moving
coordinate, then differentiate the difference of the two lab orbits. -/
theorem moving_frame {U : ℝ → H ≃ₗᵢ[ℂ] H} (hu : ∀ x, Continuous (fun t => U t x))
    {f : ℝ → H} {d : H} {t : ℝ}
    (dh : HasDerivAt (fun r => f r - U r ((U t).symm (f t))) d t) :
    HasDerivAt (fun r => (U r).symm (f r)) ((U t).symm d) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_iff_norm_sub_tendsto_zero]
  have hh : Continuous (fun r => U (t+r) ((U t).symm d)) :=
    (hu _).comp (continuous_const.add continuous_id)
  have ht := (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  simp only [add_zero,LinearIsometryEquiv.apply_symm_apply] at ht
  have he := (dh.tendsto_slope_zero.sub ht).norm
  simp only [LinearIsometryEquiv.apply_symm_apply,sub_self,sub_zero,norm_zero] at he
  refine he.congr' (Eventually.of_forall fun r => ?_)
  dsimp only
  rw [← (U (t+r)).norm_map (_ - (U t).symm d),map_sub]
  simp only [← Complex.coe_smul,map_smul,map_sub,LinearIsometryEquiv.apply_symm_apply]

variable (hd : Dense {x | ∃ y, K x y})
  (hG : ∀ p, Autonomous (fun x y => K x (y - J p x)) (G p))

include hG in
/-- Cancellation of the unbounded free part on the common domain. -/
theorem domain_deriv (p q : P) {x y : H} (hx : K x y) (t : ℝ) :
    HasDerivAt (fun r => (G p r).symm (G q r x))
      (-Complex.I • rotating (G p) (J (q-p)) t ((G p t).symm (G q t x))) t := by
  have hxq : K x ((y + J q x) - J q x) := by simpa only [add_sub_cancel_right]
  obtain ⟨hc,df⟩ := (hG q).domain (y := y + J q x) hxq t
  let u := (G p t).symm (G q t x)
  let z := G q t (y + J q x) - J (q-p) (G q t x)
  have hz : K (G q t x) (z - J p (G q t x)) := by
    dsimp only [z]
    rw [map_sub,ContinuousLinearMap.sub_apply,sub_sub_eq_add_sub,add_sub_right_comm,
      add_sub_cancel_right]
    exact hc
  have hh : HasDerivAt (fun h => G p (t+h) u) (-Complex.I • z) 0 := by
    have dh := ((hG p).generator (G q t x) z).mp hz
    refine dh.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    dsimp only
    rw [add_comm,(hG p).add]
    exact congrArg (G p r) ((G p t).apply_symm_apply _)
  have dg : HasDerivAt (fun r => G p r u) (-Complex.I • z) t := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simpa only [zero_add,add_zero] using hh.tendsto_slope_zero
  have dm := moving_frame (hG p).strong (df.sub dg)
  rw [← smul_sub,show G q t (y + J q x) - z = J (q-p) (G q t x) by
    unfold z; rw [sub_sub_cancel],map_smul] at dm
  rw [rotating_apply,LinearIsometryEquiv.apply_symm_apply]
  exact dm

include hd hG
/-- Density and strong uniform boundedness extend the interaction-picture
derivative, including its value, to every vector simultaneously for all t. -/
theorem deriv (p q : P) (x : H) (t : ℝ) :
    HasDerivAt (fun r => (G p r).symm (G q r x))
      (-Complex.I • rotating (G p) (J (q-p)) t ((G p t).symm (G q t x))) t := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (hd x)
  let Y := fun r => (G q r).trans (G p r).symm
  let W := fun r => rotating (G p) (J (q-p)) r
  let D := fun (v : H) (r : ℝ) => -Complex.I • W r (Y r v)
  have lim : TendstoUniformly (fun n => D (u n)) (D x) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hl : Tendsto (fun n => ‖J (q-p)‖ * ‖x - u n‖) atTop (𝓝 0) := by
      simpa only [sub_self,norm_zero,mul_zero] using
        ((tendsto_const_nhds (x:=x)).sub ht).norm.const_mul ‖J (q-p)‖
    filter_upwards [hl.eventually (gt_mem_nhds hε)] with n hn
    intro r
    apply lt_of_le_of_lt _ hn
    rw [dist_eq_norm]
    unfold D
    rw [← smul_sub,norm_smul,norm_neg,Complex.norm_I,one_mul,← map_sub,← map_sub]
    apply ((W r).le_opNorm _).trans
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_right (rotating_bound _ _ _) (norm_nonneg _)
  refine hasDerivAt_of_tendstoUniformly (g := fun r => Y r x) lim
    (Eventually.of_forall ?_) (unit_limit Y ht).tendsto_at t
  intro n
  obtain ⟨y,hy⟩ := hu n
  exact domain_deriv hG p q hy

variable [CompleteSpace H]

/-- Duhamel formula with the perturbation J(q-p). All integrals are
Bochner integrals on a fixed input, not operator-norm integrals. -/
theorem duhamel (p q : P) (x : H) (T : ℝ) :
    (G p T).symm (G q T x) = x + ∫ t in (0:ℝ)..T,
      -Complex.I • rotating (G p) (J (q-p)) t ((G p t).symm (G q t x)) := by
  have hc := continuous_iff_continuousAt.mpr (fun r => (deriv hd hG p q x r).continuousAt)
  have hi := (strong_apply (rotating_strong (G p) (hG p).strong (J (q-p)))
    (rotating_bound _ _) hc).const_smul (-Complex.I)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => deriv hd hG p q x t) (hi.intervalIntegrable 0 T)
  have hz : (G p 0).symm (G q 0 x) = x := by
    rw [(hG q).zero]
    exact (G p 0).injective (by rw [LinearIsometryEquiv.apply_symm_apply,(hG p).zero])
  rw [hint,hz,add_sub_cancel]

theorem integral_eq (p v : P) (s : ℝ) (x : H) (T : ℝ) :
    (G p T).symm (G (p+s • v) T x) = x + ∫ t in (0:ℝ)..T,
      ((-Complex.I * (s:ℂ)) • rotating (G p) (J v) t)
        ((G p t).symm (G (p+s • v) t x)) := by
  rw [duhamel hd hG p (p+s • v),add_sub_cancel_left,map_smul]
  simp only [ContinuousLinearMap.smul_apply,rotating_apply,← Complex.coe_smul,map_smul,mul_smul]

/-- Uniform-in-input control at any real time. -/
theorem vector_bound (p q : P) (x : H) (T : ℝ) :
    ‖G q T x - G p T x‖ ≤ |T| * ‖J (q-p)‖ * ‖x‖ := by
  rw [← (G p T).symm.norm_map (G q T x - G p T x),map_sub,
    LinearIsometryEquiv.symm_apply_apply,duhamel hd hG p q x T,add_sub_cancel_left]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ‖J (q-p)‖ * ‖x‖) ?_).trans_eq ?_
  · intro t _
    rw [norm_smul,norm_neg,Complex.norm_I,one_mul,rotating_apply,
      LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.norm_map]
    simpa only [LinearIsometryEquiv.norm_map] using (J (q-p)).le_opNorm (G q t x)
  · rw [sub_zero,mul_comm _ |T|,mul_assoc]

theorem operator_bound (p q : P) (T : ℝ) :
    ‖(G q T : H →L[ℂ] H) - (G p T : H →L[ℂ] H)‖ ≤ |T| * ‖J q - J p‖ := by
  rw [← map_sub]
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (fun x => vector_bound hd hG p q x T)

theorem strong (x : H) (T : ℝ) : Continuous (fun p => G p T x) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hc : Continuous (fun q => |T| * ‖J (q-p)‖ * ‖x‖) := by fun_prop
  have ht := hc.tendsto p
  rw [sub_self,map_zero,norm_zero,mul_zero,zero_mul] at ht
  exact squeeze_zero (fun _ => norm_nonneg _) (fun q => vector_bound hd hG p q x T) ht

#print axioms moving_frame
#print axioms domain_deriv
#print axioms deriv
#print axioms duhamel
#print axioms integral_eq
#print axioms vector_bound
#print axioms operator_bound
#print axioms strong
end Detector.General.Affine
