import KGReal

open MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Detector.Shell

theorem shell_dt {T : ℝ} (hT : 0 < T) (f : Test) (n : ℕ) :
    shell area hT (derivAt 0 f) n =
      (-((2*Real.pi*((n:ℝ)/T):ℝ):ℂ)*Complex.I) • shell area hT f n := by
  apply Lp.ext
  filter_upwards [shell_ae area hT (derivAt 0 f) n, shell_ae area hT f n,
    Lp.coeFn_smul (-((2*Real.pi*((n:ℝ)/T):ℝ):ℂ)*Complex.I) (shell area hT f n)] with u h h' h''
  rw [h,h'',Pi.smul_apply,h',smul_eq_mul,transform,transform,diff_symbol,momentum,event_zero]
  push_cast
  ring

theorem energy_detects_vector {T : ℝ} (hT : 0 < T) (f : Test)
    (hz : vacuum hT f (derivAt 0 f) - vacuum hT (derivAt 0 f) f = 0) :
    periodicVector hT (project T f) = 0 := by
  have hi : (inner (𝕜 := ℂ) (vector area hT f) (vector area hT (derivAt 0 f))).im = 0 :=
    Complex.conj_eq_iff_im.mp
      ((hermitian area hT (derivAt 0 f) f).trans (sub_eq_zero.mp hz).symm)
  have hs := (Complex.hasSum_im (lp.hasSum_inner (𝕜 := ℂ)
    (vector area hT f) (vector area hT (derivAt 0 f)))).neg
  rw [hi,neg_zero] at hs
  have hE : HasSum (fun i : ℕ => (2 * Real.pi * (((i+1:ℕ):ℝ)/T)) *
      ‖shell area hT f (i+1)‖^2) 0 := by
    apply hs.congr_fun
    intro i
    rw [vector_eq,vector_eq,shell_dt,inner_smul_right,inner_self_eq_norm_sq_to_K]
    symm
    change -((-((2*Real.pi*(((i+1:ℕ):ℝ)/T):ℝ):ℂ) * Complex.I) *
      (↑‖shell area hT f (i+1)‖ : ℂ)^2).im = _
    rw [← Complex.ofReal_pow]
    simp only [Complex.mul_im,Complex.mul_re,Complex.neg_im,Complex.neg_re,Complex.I_im,
      Complex.I_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h0 := (hasSum_zero_iff_of_nonneg (fun i : ℕ => by positivity)).mp hE
  rw [periodic_project]
  apply lp.ext
  funext i
  rw [vector_eq]
  have h1 := congrFun h0 i
  dsimp only [Pi.zero_apply] at h1
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left (by positivity)))

variable {T r : ℝ} {o : ST}

def InRadical (x : localTests o r) : Prop :=
  ∀ y : localTests o r, minkForm o r x y - minkForm o r y x = 0

theorem local_energy_iff (hT : 0 < T) (hr : 0 < r) (hs : 2*r < T)
    (x : localTests o r) :
    InRadical x ↔ periodicVector hT (project T x.val) = 0 := by
  constructor
  · intro hx
    let g : localTests o r := ⟨derivAt 0 x.val,deriv_local x.property 0⟩
    apply energy_detects_vector hT
    exact (local_commutator hT (diamond_bound x.property.1 g.property.1)
      (by positivity) hs x.property.2 g.property.2).trans (hx g)
  · intro hz y
    refine (local_commutator hT (diamond_bound x.property.1 y.property.1)
      (by positivity) hs x.property.2 y.property.2).symm.trans ?_
    change inner (𝕜 := ℂ) (periodicVector hT (project T x.val))
        (periodicVector hT (project T y.val)) -
      inner (𝕜 := ℂ) (periodicVector hT (project T y.val))
        (periodicVector hT (project T x.val)) = 0
    rw [hz,inner_zero_left,inner_zero_right,sub_self]

#print axioms shell_dt
#print axioms energy_detects_vector
#print axioms local_energy_iff


theorem area_all {F : Space → ℂ} (hF : Continuous F) (h : ∀ᵐ u ∂area, F u = 0)
    (u : Space) (hu : ‖u‖ = 1) : F u = 0 := by
  have hc : ENNReal.ofReal (4*Real.pi) / volume ball ≠ 0 :=
    (ENNReal.div_pos_iff.mpr ⟨(ENNReal.ofReal_pos.mpr (by positivity)).ne',
      measure_ball_lt_top.ne⟩).ne'
  rw [area, Measure.ae_smul_measure_iff hc, ae_map_iff measurable_direction.aemeasurable
    (measurableSet_eq_fun hF.measurable measurable_const), ae_restrict_iff'
    (show MeasurableSet ball from measurableSet_ball)] at h
  let v := (2:ℝ)⁻¹ • u
  have hv : ‖v‖ = (2:ℝ)⁻¹ := by simp [v,norm_smul,hu]
  have hv0 : ‖v‖ ≠ 0 := by rw [hv]; norm_num
  have hvb : v ∈ ball := by rw [ball,Metric.mem_ball,dist_zero_right,hv]; norm_num
  have hd : direction v = u := by
    rw [direction,hv,inv_inv]
    exact smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0) u
  have ht : ContinuousAt (fun x => F (direction x)) v :=
    hF.continuousAt.comp (continuousAt_id.norm.inv₀ hv0 |>.smul continuousAt_id)
  classical
  by_contra hne
  have hz : ∀ᶠ x in 𝓝 v, x ∈ ball ∧ F (direction x) ≠ 0 :=
    Filter.Eventually.and (Metric.isOpen_ball.mem_nhds hvb)
      (ht.eventually_ne (by exact (show F (direction v) ≠ 0 by rwa [hd])))
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hz
  apply (Metric.measure_ball_pos volume v hε).ne'
  refine measure_mono_null ?_ (ae_iff.mp h)
  intro x hx hl
  exact (hb hx).2 (hl (hb hx).1)

def ConeZero (f : Test) := ∀ ρ : ℝ, 0 < ρ → ∀ u : Space, ‖u‖ = 1 →
    (SchwartzMap.fourierTransformCLM ℂ f) (event (-ρ) (ρ • u)) = 0

/-- Vary the period only after proving the period-independent local identity. -/
theorem vector_null_cone (f : Test)
    (h : ∀ T, ∀ hT : 0 < T, 2*r < T → periodicVector hT (project T f) = 0) :
    ConeZero f := by
  intro ρ hρ u hu
  obtain ⟨i,hi⟩ := exists_nat_gt (2*r*ρ)
  let T := ((i+1:ℕ):ℝ)/ρ
  have hT : 0 < T := by unfold T; positivity
  have hR : 2*r < T := by
    apply (lt_div_iff₀ hρ).mpr
    push_cast
    linarith
  have hfreq : ((i+1:ℕ):ℝ)/T = ρ := by unfold T; field_simp
  have h1 : shell area hT f (i+1) = 0 := by
    rw [← vector_eq,← periodic_project,h T hT hR]
    rfl
  have h2 : ∀ᵐ v ∂area, transform T f (i+1) v = 0 := by
    have hh := shell_ae area hT f (i+1)
    rw [h1] at hh
    exact hh.symm.trans (Lp.coeFn_zero ℂ 2 area)
  have hh := area_all (transform_continuous _ _ _) h2 u hu
  rw [transform,momentum,hfreq] at hh
  exact (mul_eq_zero.mp hh).resolve_left (Complex.ofReal_ne_zero.mpr
    (show alpha T (i+1) ≠ 0 by unfold alpha; positivity))

theorem cone_vector_zero (hT : 0 < T) (f : Test) (h : ConeZero f) :
    periodicVector hT (project T f) = 0 := by
  rw [periodic_project]
  apply lp.ext
  funext i
  rw [vector_eq]
  apply Lp.ext
  change ⇑(shell area hT f (i+1)) =ᵐ[area] ⇑(0 : Angular area)
  filter_upwards [shell_ae area hT f (i+1),area_support,Lp.coeFn_zero ℂ 2 area] with u hf hu hz
  rw [hf,hz, transform,momentum,h _ (by positivity) u hu,mul_zero]
  rfl

theorem radical_iff_cone (hr : 0 < r) (x : localTests o r) :
    InRadical x ↔ ConeZero x.val := by
  constructor
  · intro hx
    exact vector_null_cone (r := r) _ (fun _ hT hs => (local_energy_iff hT hr hs x).mp hx)
  · intro hx
    have ht : 0 < 2*r+1 := by positivity
    exact (local_energy_iff ht hr (by linarith) x).mpr (cone_vector_zero ht _ hx)

#print axioms vector_null_cone
#print axioms cone_vector_zero
#print axioms radical_iff_cone


theorem real_test_conj_fourier {f : Test} (hf : RealTest f) (w : ST) :
    conj ((SchwartzMap.fourierTransformCLM ℂ f) w) =
      (SchwartzMap.fourierTransformCLM ℂ f) (-w) := by
  rw [SchwartzMap.fourierTransformCLM_apply, Real.fourierIntegral_eq',
    Real.fourierIntegral_eq', ← integral_conj]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [Complex.real_smul,smul_eq_mul,map_mul,← Complex.exp_conj,
    Complex.conj_ofReal,Complex.conj_I,hf,inner_neg_right]
  push_cast
  ring_nf
  rw [hf x]

def FullConeZero (f : Test) := ∀ ρ : ℝ, ∀ u : Space, ‖u‖ = 1 →
    (SchwartzMap.fourierTransformCLM ℂ f) (event (-ρ) (ρ • u)) = 0

theorem signed_cone_zero {f : Test} (hf : RealTest f) (h : ConeZero f) :
    FullConeZero f := by
  intro ρ u hu
  have hsc (t : ℝ) : event (-t) (t • u) = t • event (-1) u := by
    ext i
    cases i using Fin.cases with
    | zero => simp [event_zero]
    | succ i => simp [event_next]
  rcases lt_trichotomy ρ 0 with hn | rfl | hp
  · have he := congrArg (starRingEnd ℂ) (h (-ρ) (neg_pos.mpr hn) u hu)
    rwa [real_test_conj_fourier hf, map_zero, hsc, neg_smul, neg_neg, ← hsc] at he
  · rw [hsc]
    have hc : Continuous (fun t : ℝ => (SchwartzMap.fourierTransformCLM ℂ f) (t • event (-1) u)) :=
      (SchwartzMap.fourierTransformCLM ℂ f).continuous.comp (continuous_id.smul continuous_const)
    apply tendsto_nhds_unique (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0))
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← hsc,h t ht u hu]
  · exact h ρ hp u hu

theorem radical_iff_full_cone (hr : 0 < r) (x : localTests o r) :
    InRadical x ↔ FullConeZero x.val := by
  rw [radical_iff_cone hr]
  exact ⟨signed_cone_zero x.property.2,fun h ρ _ => h ρ⟩

#print axioms signed_cone_zero
#print axioms radical_iff_full_cone

end Detector.Shell
end
