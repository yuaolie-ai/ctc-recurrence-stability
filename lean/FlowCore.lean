import DysonCore

/-! Strong derivatives of the Schrödinger group on the graph chart over
finite particle sectors. No bound on the energy inside a sector is used. -/
open Filter Topology
open scoped Classical
noncomputable section
namespace Detector.Boson.Graph

theorem turn_continuous (T : ℝ) (q : ℕ) (x : Joint F) :
    Continuous (fun t => turn T q t x) := by
  have h (i : Bool) : Continuous (fun t => rot T q 0 i t (x i)) := by
    apply (rot_unif T q 0 i (x i)).continuous
    refine Eventually.of_forall fun s => ?_
    simp_rw [rot_single]
    fun_prop
  exact (FieldCuts.join (F := F)).continuous.comp ((h false).prodMk (h true))

theorem bare_deriv (T : ℝ) (q : ℕ) (v : Joint F) :
    HasDerivAt (fun t => turn T q (-t) (graphJ q v))
      ((-Complex.I) • ((2*Real.pi/T : ℝ):ℂ) • (v - shellP q v)) 0 := by
  let z := Complex.I • ((2*Real.pi/T : ℝ):ℂ) • (v - shellP q v)
  have h : ∀ i a, rowSpeed T q 0 i a * graphJ q v i a = z i a := by
    intro i a
    change _ = Complex.I * (((2*Real.pi/T : ℝ):ℂ) * (v - shellP q v) i a)
    rw [← acts_graphJ q v i a,rowSpeed,detune]
    cases i <;> simp [mul_assoc]
  have hd := (trial_deriv T q 0 (graphJ q v) z h (-(0:ℝ))).scomp 0 (hasDerivAt_id' (0:ℝ)).neg
  simpa only [neg_zero,trial_zero,neg_smul,one_smul,z,turn,Function.comp_def] using hd

theorem graphJ_core (d : Profile) (q : ℕ) {m : ℕ} {v : Joint F} (hv : d.field.P₂ m v = v) :
    d.field.P₂ m (graphJ q v) = graphJ q v := by
  apply PiLp.ext
  intro i
  rw [FieldCuts.proj]
  change P m (graphJ q v i) = graphJ q v i
  apply p_fix.mpr
  intro a ha
  have hi : P m (v i) = v i := d.field.component hv i
  rw [graphJ_apply,p_fix.mp hi a ha]
  split <;> simp

set_option synthInstance.maxHeartbeats 100000 in
theorem interaction_core (d : Profile) (q : ℕ) (c : ℝ) {m : ℕ} {v : Joint F}
    (hv : d.field.P₂ m v = v) :
    (d.field.particle c q).G 0 (graphJ q v) = (-Complex.I) • (c:ℂ) • fieldOnGraph d q v := by
  let D := d.field.particle c q
  have hp : D.P m (graphJ q v) = graphJ q v := graphJ_core d q hv
  have ht := (convergence d q v).const_smul (-Complex.I * (c:ℂ))
  rw [← mul_smul]
  refine tendsto_nhds_unique ?_ ht
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (m+1)] with n hn
  have he : D.C n 0 (graphJ q v) = D.G 0 (graphJ q v) := by
    rw [D.compress,D.proj_mono ((Nat.le_succ m).trans hn) hp,D.proj_mono hn (D.raise m 0 _ hp)]
  have ht' := trial_cov d q 0 0 c n (graphJ q v)
  rw [trial_zero,trial_zero] at ht'
  exact he.symm.trans ht'

#print axioms turn_continuous
#print axioms bare_deriv
#print axioms interaction_core

/-- The isometry in the moving frame is strongly continuous. It need
only be differentiable on the initial vector to differentiate a path. -/
theorem turn_product (T : ℝ) (q : ℕ) {f : ℝ → Joint F} {a b : Joint F}
    (hf : HasDerivAt f a 0)
    (hb : HasDerivAt (fun t => turn T q (-t) (f 0)) b 0) :
    HasDerivAt (fun t => turn T q (-t) (f t)) (b + a) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf hb ⊢
  simp only [zero_add] at hf hb ⊢
  have hc : Tendsto (fun t => turn T q (-t) a) (𝓝[≠] (0:ℝ)) (𝓝 a) := by
    have h : Continuous (fun t => turn T q (-t) a) :=
      (turn_continuous T q a).comp continuous_id.neg
    simpa only [neg_zero,turn_zero] using (h.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have h : Tendsto (fun t => turn T q (-t) (t⁻¹ • (f t - f 0))) (𝓝[≠] (0:ℝ)) (𝓝 a) := by
    apply hc.congr_dist
    simp only [dist_eq_norm,← turn_sub,turn_norm]
    simpa only [dist_eq_norm,norm_sub_rev a] using tendsto_iff_dist_tendsto_zero.mp hf
  apply (hb.add h).congr
  intro t
  dsimp only
  have hm (x : Joint F) : turn T q (-t) (t⁻¹ • x) = t⁻¹ • turn T q (-t) x :=
    (turn_bounded T q (-t)).toContinuousLinearEquiv.toContinuousLinearMap.map_smul_of_tower _ _
  rw [hm,turn_sub,← smul_add]
  congr 1
  abel

theorem flow_core (d : Profile) (q : ℕ) (c : ℝ)
    {W : ℝ → Joint F ≃ₗᵢ[ℂ] Joint F}
    (hW : ∀ t, (d.field.particle c q).IsEvolution t (W t))
    {m : ℕ} {v : Joint F} (hv : d.field.P₂ m v = v) :
    HasDerivAt (fun t => flow d.T q W t (graphJ q v))
      ((-Complex.I) • action q (step d) c (fieldOnGraph d q) v) 0 := by
  let D := d.field.particle c q
  have hp : D.P m (graphJ q v) = graphJ q v := graphJ_core d q hv
  have hf := (d.field.particle c q).dyson_core_deriv hW hp
  rw [interaction_core d q c hv] at hf
  rw [action_apply,smul_add]
  apply turn_product d.T q hf
  rw [D.at_zero (hW 0)]
  exact bare_deriv d.T q v

#print axioms turn_product
#print axioms flow_core
end Detector.Boson.Graph
