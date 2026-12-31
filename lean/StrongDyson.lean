import Detector

/-! Dyson evolution for uniformly bounded, strongly continuous generators.

This extends the bounded construction of Detector.lean from operator-norm
continuity to strong continuity. In particular, perturbations transported
by a strongly continuous free group need no norm-continuity hypothesis.
The input Hilbert space may have arbitrary dimension. -/
open Filter Topology Asymptotics MeasureTheory
open scoped ComplexInnerProductSpace Interval
noncomputable section
namespace Detector.Instability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T M : ℝ} {G : ℝ → E →L[ℂ] E}

/-- Uniform boundedness and strong continuity suffice even on a moving vector. -/
theorem strong_apply (hG : ∀ x, Continuous (fun t => G t x)) (hM : ∀ t, ‖G t‖ ≤ M)
    {f : ℝ → E} (hf : Continuous f) : Continuous (fun t => G t (f t)) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  have hz : Tendsto (fun t => ‖f t - f s‖) (𝓝 s) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hf.tendsto s)
  have he : Tendsto (fun t => G t (f t - f s)) (𝓝 s) (𝓝 0) := by
    apply squeeze_zero_norm (a := fun t => M * ‖f t - f s‖)
    · intro t
      exact ((G t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _))
    · simpa only [mul_zero] using hz.const_mul M
  simpa only [map_sub,sub_add_cancel,zero_add] using he.add ((hG (f s)).tendsto s)

variable [CompleteSpace E]

theorem coeff_cont (hG : ∀ x, Continuous (fun t => G t x)) (hM : ∀ t, ‖G t‖ ≤ M)
    (c : ℝ) (n : ℕ) (x : E) : Continuous (dysonCoeff G c n x) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hc := strong_apply hG hM ih
    refine continuous_iff_continuousAt.mpr ?_
    intro t
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable c t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).continuousAt

theorem coeff_time (hG : ∀ x, Continuous (fun t => G t x)) (hM : ∀ t, ‖G t‖ ≤ M)
    (c : ℝ) (n : ℕ) (x : E) (t : ℝ) :
    HasDerivAt (dysonCoeff G c (n+1) x) (G t (dysonCoeff G c n x t)) t := by
  have hc := strong_apply hG hM (coeff_cont hG hM c n x)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable c t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

set_option maxHeartbeats 1800000 in
/-- Local uniform derivative domination justifies termwise differentiation. -/
theorem strong_time_deriv (hG : ∀ x, Continuous (fun t => G t x)) (hM : ∀ t, ‖G t‖ ≤ M)
    (c : ℝ) (x : E) (t : ℝ) :
    HasDerivAt (fun y => ∑' n, dysonCoeff G c n x y)
      (G t (∑' n, dysonCoeff G c n x t)) t := by
  have hM0 := (norm_nonneg (G c)).trans (hM c)
  let R := |t-c| + 1
  have hD (n : ℕ) (y : ℝ) (hy : y ∈ Set.Ioo (t-1) (t+1)) :
      ‖G y (dysonCoeff G c n x y)‖ ≤ M * ((M * R)^n / (n.factorial : ℝ) * ‖x‖) := by
    have h1 : |y-t| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h2 : |y-c| ≤ R := by
      unfold R
      linarith [abs_sub_le y t c]
    refine ((G y).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _)).trans ?_)
    apply mul_le_mul_of_nonneg_left _ hM0
    refine (dysonCoeff_norm hM c n x y).trans ?_
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg hM0 (abs_nonneg _)) (mul_le_mul_of_nonneg_left h2 hM0) n)
        (Nat.cast_nonneg _)) (norm_nonneg _)
  have ht : t ∈ Set.Ioo (t-1) (t+1) := ⟨by linarith, by linarith⟩
  have hsum := dysonCoeff_summable hM c x t
  have hdr := hasDerivAt_tsum_of_isPreconnected
    (g := fun n => dysonCoeff G c (n+1) x)
    (g' := fun n y => G y (dysonCoeff G c n x y))
    (((Real.summable_pow_div_factorial (M * R)).mul_right ‖x‖).mul_left M)
    isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => coeff_time hG hM c n x y) hD ht ((summable_nat_add_iff 1).mpr hsum) ht
  rw [(G t).map_tsum hsum]
  refine (hdr.const_add x).congr_of_eventuallyEq (Eventually.of_forall ?_)
  intro y
  exact (dysonCoeff_summable hM c x y).tsum_eq_zero_add

theorem coeff_add (hG : ∀ x, Continuous (fun t => G t x)) (hM : ∀ t, ‖G t‖ ≤ M)
    (c : ℝ) (n : ℕ) (x y : E) (t : ℝ) :
    dysonCoeff G c n (x+y) t = dysonCoeff G c n x t + dysonCoeff G c n y t := by
  induction n generalizing t with
  | zero => simp [dysonCoeff]
  | succ n ih =>
    simp_rw [dysonCoeff, ih, map_add]
    exact intervalIntegral.integral_add
      ((strong_apply hG hM (coeff_cont hG hM c n x)).intervalIntegrable c t)
      ((strong_apply hG hM (coeff_cont hG hM c n y)).intervalIntegrable c t)

/-- Sum the iterated integrals as a linear operator on input vectors. -/
noncomputable def strongEvolution (hG : ∀ x, Continuous (fun t => G t x)) (hM : ∀ t, ‖G t‖ ≤ M)
    (c t : ℝ) : E →ₗ[ℂ] E where
  toFun x := ∑' n, dysonCoeff G c n x t
  map_add' x y := by
    simp_rw [coeff_add hG hM c]
    exact (dysonCoeff_summable hM c x t).tsum_add (dysonCoeff_summable hM c y t)
  map_smul' a x := by
    simp_rw [dysonCoeff_smul c]
    exact (dysonCoeff_summable hM c x t).tsum_const_smul a

theorem strongEvolution_base (hG : ∀ x, Continuous (fun t => G t x)) (hM : ∀ t, ‖G t‖ ≤ M)
    (c : ℝ) (x : E) : strongEvolution hG hM c c x = x := by
  change (∑' n, dysonCoeff G c n x c) = x
  rw [(dysonCoeff_summable hM c x c).tsum_eq_zero_add]
  simp [dysonCoeff]


/-- The two time orientations are inverse on the entire Hilbert space. -/
theorem strongly_continuous_unitary (hT : 0 < T) (G : ℝ → E →L[ℂ] E)
    (hG : ∀ x, Continuous (fun t => G t x)) (hM : ∀ t, ‖G t‖ ≤ M)
    (skew : ∀ t x, ⟪x, G t x⟫ + ⟪G t x, x⟫ = 0) :
    ∃ W : E ≃ₗᵢ[ℂ] E, (∀ x, HasSum (fun k => dysonCoeff G 0 k x T) (W x)) ∧
      (∀ x, HasSum (fun k => dysonCoeff G T k x 0) (W.symm x)) := by
  obtain ⟨W, wf, wb⟩ := cutoff_unitary hT G
    (strongEvolution hG hM 0) (strongEvolution hG hM T) (fun t _ => skew t)
    (fun x t _ => (strong_time_deriv hG hM 0 x t).hasDerivWithinAt)
    (fun x t _ => (strong_time_deriv hG hM T x t).hasDerivWithinAt)
    (strongEvolution_base hG hM 0) (strongEvolution_base hG hM T)
  refine ⟨W, ?_, ?_⟩
  · intro x
    rw [wf]
    exact (dysonCoeff_summable hM 0 x T).hasSum
  · intro x
    rw [wb]
    exact (dysonCoeff_summable hM T x 0).hasSum

variable {W : ℝ → E →L[ℂ] E}

omit [CompleteSpace E] in
theorem interaction_bound (hb : ∀ t, ‖W t‖ ≤ M) (c t : ℝ) :
    ‖(-Complex.I * (c : ℂ)) • W t‖ ≤ |c| * M := by
  simpa [norm_smul] using mul_le_mul_of_nonneg_left (hb t) (abs_nonneg c)

omit [CompleteSpace E] in
/-- This uniform estimate controls all terms of order at least two. -/
theorem dyson_tail {V : E ≃ₗᵢ[ℂ] E} {c : ℝ} (hb : ∀ t, ‖W t‖ ≤ M)
    (series : ∀ x, HasSum (fun n => dysonCoeff (fun t => (-Complex.I * (c:ℂ)) • W t)
      0 n x T) (V x)) (hc : |c| ≤ 1) (x : E) :
    ‖V x - (x + c • ((-Complex.I) • (∫ t in (0:ℝ)..T, W t x)))‖ ≤
      ((∑' k : ℕ, (M * |T|)^(k+2) / ((k+2).factorial : ℝ)) * ‖x‖) * c^2 := by
  let A := fun t => (-Complex.I * (c:ℂ)) • W t
  have first : dysonCoeff A 0 1 x T = c • ((-Complex.I) • (∫ t in (0:ℝ)..T, W t x)) := by
    simp only [A,dysonCoeff,ContinuousLinearMap.smul_apply,intervalIntegral.integral_smul]
    rw [← smul_assoc,Complex.real_smul,mul_comm (c:ℂ)]
  have h0 : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  have hs := (hasSum_nat_add_iff' 2).mpr (series x)
  rw [Finset.sum_range_succ,Finset.range_one,Finset.sum_singleton,
    show dysonCoeff A 0 0 x T = x from rfl,first] at hs
  have hm := ((summable_nat_add_iff 2).mpr
    (Real.summable_pow_div_factorial (M * |T|))).hasSum
  apply hs.norm_le_of_bounded ((hm.mul_right ‖x‖).mul_right (c^2))
  intro k
  apply (dysonCoeff_norm (interaction_bound hb c) 0 (k+2) x T).trans
  rw [sub_zero, mul_assoc, mul_pow]
  have hpow := (pow_le_pow_of_le_one (abs_nonneg c) hc (Nat.le_add_left 2 k)).trans_eq
    (sq_abs c)
  calc
    _ = (M * |T|)^(k+2) / ((k+2).factorial:ℝ) * ‖x‖ * |c|^(k+2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Existence and differentiability in the real coupling. The field of
operators need only be strongly continuous, with a global norm bound.
The derivative is the vector-valued Bochner integral of the generator. -/
theorem strong_dyson (hT : 0 < T) (W : ℝ → E →L[ℂ] E)
    (hc : ∀ x, Continuous (fun t => W t x)) (hb : ∃ M : ℝ, ∀ t, ‖W t‖ ≤ M)
    (hs : ∀ t x, ⟪x,W t x⟫ = ⟪W t x,x⟫) :
    ∃ U : ℝ → E ≃ₗᵢ[ℂ] E,
      (∀ (c : ℝ) x, HasSum (fun n => dysonCoeff (fun t => (-Complex.I * (c:ℂ)) • W t)
        0 n x T) (U c x)) ∧
      (∀ x, U 0 x = x) ∧
      (∀ x, HasDerivAt (fun c => U c x) ((-Complex.I) • (∫ t in (0:ℝ)..T, W t x)) 0) := by
  obtain ⟨M,hM⟩ := hb
  have sk (c t : ℝ) (x : E) :
      ⟪x,((-Complex.I * (c:ℂ)) • W t) x⟫ +
      ⟪((-Complex.I * (c:ℂ)) • W t) x,x⟫ = 0 := by
    simp only [ContinuousLinearMap.smul_apply,inner_smul_left,inner_smul_right,
      hs t x,map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal]
    ring
  choose U hU _ using fun (c : ℝ) => strongly_continuous_unitary hT
    (fun t => (-Complex.I * (c:ℂ)) • W t)
    (fun x => continuous_const.smul (hc x)) (interaction_bound hM c) (sk c)
  have h0 (x : E) : U 0 x = x := by
    simpa [sub_eq_zero] using dyson_tail hM (hU 0) (by simp) x
  refine ⟨U,hU,h0,?_⟩
  intro x
  let y := (-Complex.I) • (∫ t in (0:ℝ)..T, W t x)
  have hr : (fun c => U c x - (x + c • y)) =O[𝓝 (0:ℝ)] (fun c => c^2) := by
    apply IsBigO.of_bound ((∑' k : ℕ, (M * |T|)^(k+2) / ((k+2).factorial : ℝ)) * ‖x‖)
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) zero_lt_one] with c h
    have ht : |c| < 1 := by simpa [Metric.mem_ball,Real.dist_eq] using h
    rw [Real.norm_of_nonneg (sq_nonneg c)]
    exact dyson_tail hM (hU c) ht.le x
  rw [hasDerivAt_iff_isLittleO]
  simpa only [h0,sub_zero,sub_add_eq_sub_sub,pow_one,y] using
    hr.trans_isLittleO (isLittleO_pow_pow (by decide : 1 < 2))

omit [CompleteSpace E] in
/-- A Dyson sum fixes its endpoint uniquely, independently of construction. -/
theorem dyson_unique {U V : E ≃ₗᵢ[ℂ] E}
    (hU : ∀ x, HasSum (fun k => dysonCoeff G 0 k x T) (U x))
    (hV : ∀ x, HasSum (fun k => dysonCoeff G 0 k x T) (V x)) :
    U = V := by
  ext x
  exact (hU x).unique (hV x)

/-- A Dyson endpoint comes from a differentiable trajectory on each vector. -/
theorem orbit_from_sum {L : ℝ → E →L[ℂ] E} {U : E ≃ₗᵢ[ℂ] E}
    (hc : ∀ x, Continuous (fun t => L t x)) (hb : ∃ M : ℝ, ∀ t, ‖L t‖ ≤ M)
    (hs : ∀ t x, ⟪x,L t x⟫ + ⟪L t x,x⟫ = 0)
    (hu : ∀ x, HasSum (fun n => dysonCoeff L 0 n x T) (U x)) (x : E) :
    ∃ f : ℝ → E, f 0 = x ∧ f T = U x ∧
      (∀ t, HasDerivAt f (L t (f t)) t) ∧ (∀ t, 0 ≤ t → ‖f t‖ = ‖x‖) := by
  obtain ⟨M,hM⟩ := hb
  let f := fun t => ∑' n, dysonCoeff L 0 n x t
  have h0 : f 0 = x := strongEvolution_base hc hM 0 x
  have hd : ∀ t, HasDerivAt f (L t (f t)) t := strong_time_deriv hc hM 0 x
  refine ⟨f,h0,(hu x).tsum_eq,hd,?_⟩
  intro t ht
  rcases ht.eq_or_lt with h|h
  · rw [← h,h0]
  rw [skew_norm_const h L (fun t _ => hs t) f (fun s _ => (hd s).hasDerivWithinAt),h0]

omit [CompleteSpace E] in
/-- Compare exact solutions by differentiating their mutual inner product. -/
theorem cross_compare {f g : ℝ → E} {K L : ℝ → E →L[ℂ] E} {b : ℝ}
    (hT : 0 < T)
    (hs : ∀ t x y, ⟪x,L t y⟫ + ⟪L t x,y⟫ = 0)
    (hf : ∀ t, HasDerivAt f (K t (f t)) t) (hg : ∀ t, HasDerivAt g (L t (g t)) t)
    (nf : ∀ t, 0 ≤ t → ‖f t‖ = ‖f 0‖) (ng : ∀ t, 0 ≤ t → ‖g t‖ = ‖g 0‖)
    (hd : ∀ t, ‖K t - L t‖ ≤ b) :
    ‖⟪g T,f T⟫ - ⟪g 0,f 0⟫‖ ≤ ‖g 0‖ * (T * b * ‖f 0‖) := by
  let H := fun t => ⟪g t,(K t - L t) (f t)⟫
  have hder (t : ℝ) : HasDerivAt (fun s => ⟪g s,f s⟫) (H t) t := by
    have he : H t = ⟪g t,K t (f t)⟫ + ⟪L t (g t),f t⟫ := by
      unfold H
      rw [ContinuousLinearMap.sub_apply,inner_sub_right,sub_eq_add_neg,
        neg_eq_iff_add_eq_zero.mpr (hs t (g t) (f t))]
    rw [he]
    exact (hg t).inner ℂ (hf t)
  have hn (t : ℝ) (ht : t ∈ Set.Icc 0 T) : ‖H t‖ ≤ ‖g 0‖ * (b * ‖f 0‖) := by
    apply (norm_inner_le_norm (𝕜 := ℂ) (g t) _).trans
    rw [ng t ht.1,← nf t ht.1]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact ((K t - L t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hd t) (norm_nonneg _))
  have hm := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => ⟪g t,f t⟫) (f' := H) (C := ‖g 0‖ * (b * ‖f 0‖))
    (fun t _ => (hder t).hasDerivWithinAt) hn
    (Set.left_mem_Icc.mpr hT.le) (Set.right_mem_Icc.mpr hT.le)
  rw [sub_zero,Real.norm_eq_abs,abs_of_pos hT] at hm
  exact hm.trans_eq (by ring)

/-- Lipschitz continuity in a uniform operator-norm perturbation. The bound
is valid at any real coupling and requires only strong time continuity. -/
theorem dyson_lipschitz {c d : ℝ} {W V : ℝ → E →L[ℂ] E} {U R : E ≃ₗᵢ[ℂ] E}
    (hT : 0 < T)
    (wc : ∀ x, Continuous (fun t => W t x)) (wb : ∃ M : ℝ, ∀ t, ‖W t‖ ≤ M)
    (ws : ∀ t x y, ⟪x,W t y⟫ = ⟪W t x,y⟫)
    (vc : ∀ x, Continuous (fun t => V t x)) (vb : ∃ M : ℝ, ∀ t, ‖V t‖ ≤ M)
    (vs : ∀ t x y, ⟪x,V t y⟫ = ⟪V t x,y⟫)
    (hu : ∀ x, HasSum (fun n => dysonCoeff (fun t => (-Complex.I * (c:ℂ)) • W t)
      0 n x T) (U x))
    (hr : ∀ x, HasSum (fun n => dysonCoeff (fun t => (-Complex.I * (c:ℂ)) • V t)
      0 n x T) (R x))
    (hd : ∀ t, ‖W t - V t‖ ≤ d) (x : E) :
    ‖U x - R x‖ ≤ T * |c| * d * ‖x‖ := by
  let z := U x - R x
  let y := R.symm z
  obtain ⟨M,hw⟩ := wb
  obtain ⟨N,hv⟩ := vb
  let K := fun t => (-Complex.I * (c:ℂ)) • W t
  let L := fun t => (-Complex.I * (c:ℂ)) • V t
  have hk (t : ℝ) (a : E) : ⟪a,K t a⟫ + ⟪K t a,a⟫ = 0 := by
    simp only [K,ContinuousLinearMap.smul_apply,inner_smul_left,inner_smul_right,
      ws t a a,map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal]
    ring
  have hl (t : ℝ) (a b : E) : ⟪a,L t b⟫ + ⟪L t a,b⟫ = 0 := by
    simp only [L,ContinuousLinearMap.smul_apply,inner_smul_left,inner_smul_right,
      vs t a b,map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal]
    ring
  obtain ⟨f,hf0,hfT,hf,nf⟩ := orbit_from_sum (L := K)
    (fun v => continuous_const.smul (wc v)) ⟨_, interaction_bound hw c⟩ hk hu x
  obtain ⟨g,hg0,hgT,hg,ng⟩ := orbit_from_sum (L := L)
    (fun v => continuous_const.smul (vc v)) ⟨_, interaction_bound hv c⟩ (fun t a => hl t a a) hr y
  have hb (t : ℝ) : ‖K t - L t‖ ≤ |c| * d := by
    unfold K L
    rw [← smul_sub]
    exact interaction_bound (W := fun t => W t - V t) hd c t
  have hm := cross_compare hT hl hf hg (by rw [hf0]; exact nf) (by rw [hg0]; exact ng) hb
  have hRy : R y = z := R.apply_symm_apply z
  rw [hfT,hgT,hf0,hg0,← R.inner_map_map y x,← inner_sub_right,hRy,
    show ‖y‖ = ‖z‖ from R.symm.norm_map z,← mul_assoc T] at hm
  change ‖⟪z,z⟫‖ ≤ _ at hm
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg z),sq] at hm
  by_cases h : z = 0
  · have hd0 : 0 ≤ d := (norm_nonneg _).trans (hd 0)
    change ‖z‖ ≤ _
    rw [h,norm_zero]
    positivity
  exact le_of_mul_le_mul_left hm (norm_pos_iff.mpr h)

#print axioms strong_apply
#print axioms strong_time_deriv
#print axioms strongly_continuous_unitary
#print axioms dyson_tail
#print axioms strong_dyson
#print axioms dyson_unique
#print axioms orbit_from_sum
#print axioms cross_compare
#print axioms dyson_lipschitz
end Detector.Instability
