import VectorLattice
open Filter Topology MeasureTheory Detector.Generator Detector.Stone Detector.Spectral
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000
namespace Detector.Reading
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : H → H → Prop} {G : ℝ → H ≃ₗᵢ[ℂ] H}
    {P : PVM H} {ν : H → Measure ℝ} {L : ℕ → H →L[ℂ] H}

/-- 28. The change of variables stays bounded at arbitrarily high energy. -/
theorem compressed (E : ℝ) :
    ‖1 / (1 + Complex.I*(E:ℂ))‖ = 1 / Real.sqrt (1+E^2) := by
  rw [norm_div,norm_one,Complex.norm_def,Complex.normSq_apply]
  simp [Complex.mul_re,Complex.mul_im,sq]

/-- 29. The scalar measure agrees with the probability of the projection. -/
theorem weight_reading (r : Resolves K G P ν L) (x : H) (s : Set ℝ) (hs : MeasurableSet s) :
    ⟪x,P.proj s x⟫ = ((ν x).real s : ℂ) ∧ (ν x).real s = ‖P.proj s x‖^2 := by
  refine ⟨?_,r.weight s hs x⟩
  rw [r.indicator s hs x,integral_indicator hs,setIntegral_const,Complex.real_smul,mul_one]

/-- 30. Exact mass of a shell between two cutoffs, including its boundary convention. -/
theorem tail (a : Resolves K G P ν L) (hG : Autonomous K G) (x : H)
    (n m : ℕ) (hn : n ≤ m) :
    ‖L m x - L n x‖^2 =
      ∫ v in {v : ℝ | (n:ℝ) < |v| ∧ |v| ≤ (m:ℝ)}, v^2 ∂ν x := by
  obtain ⟨hk,hu⟩ := generator_data hG
  obtain ⟨R⟩ := reg_exists hk hu
  obtain ⟨M,hr,h⟩ := energy_model hk hu R
  let e := fun z : spectrum ℂ R.R => energy z.val
  have hm : Measurable e := energy_measurable.comp measurable_subtype_coe
  have he : ∀ x, ∀ᵐ z ∂M.μ x, (1+Complex.I*(e z:ℂ))*z.val = 1 :=
    fun v => (h v).mono fun _ u => u.2
  obtain ⟨Q,N,b⟩ := push_resolution hG R hr hm he (fun v => (h v).mono fun _ u => u.1)
  have hν := a.measure_unique b
  have hcuts (j : ℕ) :
      Rep M (fun z => truncE j (e z)) (L j) := by
    obtain ⟨A,hA⟩ := cut_rep M hm j
    have eq : L j = A := by
      apply diagonal_ext
      intro y
      rw [a.cutoff,hν,integral_map hm.aemeasurable (truncE_meas j).aestronglyMeasurable]
      exact (hA.expectation y).symm
    rw [eq]
    exact hA
  let S := {v : ℝ | (n:ℝ) < |v| ∧ |v| ≤ (m:ℝ)}
  have hs : MeasurableSet S := (measurableSet_lt measurable_const (continuous_abs : Continuous (abs : ℝ → ℝ)).measurable).inter
      (measurableSet_le (continuous_abs : Continuous (abs : ℝ → ℝ)).measurable measurable_const)
  have hf : Measurable (S.indicator (fun v : ℝ => v^2)) := (measurable_id.pow_const _).indicator hs
  rw [← integral_indicator hs,hν,integral_map hm.aemeasurable hf.aestronglyMeasurable]
  change ‖(L m - L n) x‖^2 = _
  rw [((hcuts m).sub (hcuts n)).integral_sq]
  apply integral_congr_ae
  filter_upwards with z
  have hnm : (n:ℝ) ≤ m := by exact_mod_cast hn
  by_cases h1 : |e z| ≤ n
  · simp [S,truncE,h1,h1.trans hnm,not_lt.mpr h1]
  by_cases h2 : |e z| ≤ m
  · simp [S,truncE,h1,h2,lt_of_not_ge h1,Complex.norm_real,Real.norm_eq_abs]
  · simp [S,truncE,h1,h2]

/-- A global Lipschitz bound, with no spectral cutoff. -/
theorem wave_change (E u v : ℝ) :
    ‖wave v E - wave u E‖ ≤ |E| * |v-u| := by
  have hd := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := |E|) (fun s _ => (wave_deriv E s).hasDerivWithinAt)
    (fun s _ => by simp only [norm_mul,wave_unit,norm_neg,Complex.norm_I,
      Complex.norm_real,Real.norm_eq_abs,one_mul,mul_one,le_refl])
    (Set.mem_univ u) (Set.mem_univ v)
  simpa only [Real.norm_eq_abs] using hd

/-- 31. Both the pointwise limit and the integrable majorant. -/
theorem quotient (E : ℝ) :
    let q := fun h : ℝ => (wave h E - 1)/(h:ℂ)
    Tendsto q (𝓝[≠] (0:ℝ)) (𝓝 (-Complex.I*(E:ℂ))) ∧
    ∀ h : ℝ, ‖q h + Complex.I*(E:ℂ)‖^2 ≤ 4*E^2 := by
  intro q
  have hw : wave 0 E = 1 := by simp [wave]
  constructor
  · have hd := (wave_deriv E 0).tendsto_slope_zero
    rw [hw,one_mul,neg_mul,mul_comm (E:ℂ),← neg_mul] at hd
    exact hd.congr fun h => by
      simp only [q,zero_add,hw,Complex.real_smul,Complex.ofReal_inv,div_eq_inv_mul]
  · intro h
    have hb := wave_change E 0 h
    rw [hw,sub_zero] at hb
    have hq : ‖q h‖ ≤ |E| := by
      unfold q
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs]
      by_cases hn : h = 0
      · simp [hn]
      exact (div_le_iff₀ (abs_pos.mpr hn)).mpr hb
    have hs := norm_add_le (q h) (Complex.I * (E:ℂ))
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] at hs
    refine (pow_le_pow_left₀ (norm_nonneg _) (show ‖q h + Complex.I * (E:ℂ)‖ ≤ 2*|E|
      by linarith) 2).trans_eq ?_
    rw [mul_pow,sq_abs]; norm_num

/-- General spectral residual, in the measure of the supplied resolution. -/
theorem spectral_error (a : Resolves K G P ν L) (hG : Autonomous K G) (x : H)
    (T : ℝ) (c : ℂ) :
    ‖G T x - c • x‖^2 = ∫ v, ‖wave T v - c‖^2 ∂ν x := by
  obtain ⟨hk,hu⟩ := generator_data hG
  obtain ⟨R⟩ := reg_exists hk hu
  obtain ⟨M,hr,h⟩ := energy_model hk hu R
  let e := fun z : spectrum ℂ R.R => energy z.val
  have hm : Measurable e := energy_measurable.comp measurable_subtype_coe
  have he : ∀ x, ∀ᵐ z ∂M.μ x, (1+Complex.I*(e z:ℂ))*z.val = 1 :=
    fun v => (h v).mono fun _ u => u.2
  obtain ⟨Q,N,b⟩ := push_resolution hG R hr hm he (fun v => (h v).mono fun _ u => u.1)
  have hw := dynamics_rep hG R hr (wave_rep M hm) he T
  have eq := (hw.sub ((Rep.one M).scale c)).integral_sq x
  have hf : Measurable (fun v => ‖wave T v - c‖^2) :=
    ((wave_meas T).sub measurable_const).norm.pow_const _
  rw [a.measure_unique b,integral_map hm.aemeasurable hf.aestronglyMeasurable]
  simpa only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,LinearIsometryEquiv.coe_coe,mul_one] using eq

/-- 32. Packet estimate, valid for every normalized vector in the window. -/
theorem packet (a : Resolves K G P ν L) (hG : Autonomous K G) (T E δ : ℝ) (x : H)
    (hx : ‖x‖ = 1) (hp : P.proj (Metric.ball E δ) x = x) :
    ‖G T x - wave T E • x‖^2 ≤ T^2*δ^2 := by
  haveI := a.finite x
  have hs : MeasurableSet (Metric.ball E δ) := Metric.isOpen_ball.measurableSet
  have ho := a.orthogonal hs.compl hs disjoint_compl_left
  have h0 : P.proj (Metric.ball E δ)ᶜ x = 0 := by
    have hi := DFunLike.congr_fun ho x
    change P.proj _ (P.proj _ x) = 0 at hi
    rwa [hp] at hi
  have hm : ∀ᵐ v ∂ν x, v ∈ Metric.ball E δ := by
    have ha := a.weight _ hs.compl x
    rw [h0,norm_zero,zero_pow (by decide : 2 ≠ 0)] at ha
    exact (ae_iff).mpr ((measureReal_eq_zero_iff).mp ha)
  rw [spectral_error a hG]
  have hbound : ∀ᵐ v ∂ν x, ‖wave T v-wave T E‖^2 ≤ T^2*δ^2 := by
    filter_upwards [hm] with v hv
    rw [Metric.mem_ball,Real.dist_eq] at hv
    have h := wave_change T E v
    rw [show wave v T = wave T v by simp [wave,mul_comm v T],
        show wave E T = wave T E by simp [wave,mul_comm E T]] at h
    have h' := h.trans (mul_le_mul_of_nonneg_left hv.le (abs_nonneg T))
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h' 2
  have hf : Measurable (fun v => ‖wave T v - wave T E‖^2) :=
    ((wave_meas T).sub measurable_const).norm.pow_const _
  have hi := (integrable_const (μ := ν x) (T^2*δ^2)).mono' hf.aestronglyMeasurable
    (hbound.mono fun v hv => by simpa [Real.norm_eq_abs] using hv)
  apply (integral_mono_ae hi (integrable_const _) hbound).trans_eq
  rw [integral_const,a.total,hx]; simp

theorem packet_exists (a : Resolves K G P ν L) (hG : Autonomous K G) (T E δ : ℝ)
    (he : (E:ℂ) ∈ spec K) (hd : 0 < δ) :
    ∃ x, ‖x‖ = 1 ∧ P.proj (Metric.ball E δ) x = x ∧
      ‖G T x - wave T E • x‖^2 ≤ T^2*δ^2 := by
  let Q := P.proj (Metric.ball E δ)
  obtain ⟨y,hy⟩ : ∃ y, Q y ≠ 0 := by
    by_contra! h
    exact (a.support E |>.mp he δ hd) (ContinuousLinearMap.ext h)
  let x := (‖Q y‖:ℂ)⁻¹ • Q y
  have hn : ‖x‖ = 1 := by
    unfold x
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have hp : Q x = x := by
    have h : Q (Q y) = Q y := DFunLike.congr_fun (P.idempotent _ Metric.isOpen_ball.measurableSet) y
    simp only [x,map_smul,h]
  exact ⟨x,hn,hp,packet a hG T E δ x hn hp⟩

end Detector.Reading

#print axioms Detector.Reading.compressed
#print axioms Detector.Reading.weight_reading
#print axioms Detector.Reading.tail
#print axioms Detector.Reading.wave_change
#print axioms Detector.Reading.quotient
#print axioms Detector.Reading.spectral_error
#print axioms Detector.Reading.packet
#print axioms Detector.Reading.packet_exists
