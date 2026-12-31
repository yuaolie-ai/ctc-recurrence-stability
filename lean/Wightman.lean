import CompactTime
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-!
# Distributional periodization of the massless Minkowski vacuum

This file uses the positive-frequency null-ray form of the massless
Wightman distribution in four dimensions. The radial Fourier integral has
weight r dr / (16 π³). Its regularization by exp(-ε r) is evaluated by
exp_moment. The angular measure and the concerted pairing of the two
spacetime tests are exactly the ones in CompactTime.

The proof is on products of compactly supported spacetime Schwartz tests.
image_sum sums individual boundary values, not just a single Abel limit.
The intermediate large period in wightman_limit isolates the singular image.
-/
open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace Detector.Shell
open scoped FourierTransform
open Asymptotics

/-- Coordinates transverse to the compactified time axis. -/
def spatial (x : ST) : Space :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm (fun i => x i.succ)

theorem event_spatial (x : ST) : event (x 0) (spatial x) = x := by
  ext i
  cases i using Fin.cases
  · exact event_zero _ _
  · exact event_next _ _ _

theorem time_cont (j : Fin 4) : Continuous (fun x : ST => x j) :=
  (continuous_apply j).comp (PiLp.continuousLinearEquiv 2 ℝ _).continuous

theorem continuous_spatial : Continuous spatial := by
  refine (PiLp.continuousLinearEquiv 2 ℝ _).symm.continuous.comp ?_
  exact continuous_pi (fun i => (time_cont i.succ))

abbrev Sample := Space × ST × ST
def μ : Measure Sample := area.prod (volume.prod volume)
def w (f g : Test) (z : Sample) : ℂ := conj (f z.2.1) * g z.2.2
def coord (x y : ST) : ℝ × Space := (x 0 - y 0, spatial x - spatial y)
def ray (u : Space) (p : ℝ × Space) : ℝ := p.1 - inner (𝕜 := ℝ) p.2 u
def D (z : Sample) : ℝ := ray z.1 (coord z.2.1 z.2.2)
def act (f g : Test) (k : ℝ → ℂ) : ℂ := ∫ z, w f g z * k (D z) ∂μ
def BoundedPair (f g : Test) (R : ℝ) : Prop :=
  ∀ x y, f x ≠ 0 → g y ≠ 0 → |x 0 - y 0| + ‖spatial x - spatial y‖ ≤ R

theorem coord_cont : Continuous (fun p : ST × ST => coord p.1 p.2) := by
  unfold coord
  exact ((time_cont 0 |>.comp continuous_fst).sub
    ((time_cont 0).comp continuous_snd)).prodMk
      ((continuous_spatial.comp continuous_fst).sub (continuous_spatial.comp continuous_snd))

theorem D_cont : Continuous D := by
  have hh := coord_cont.comp (continuous_snd : Continuous (fun z : Sample => z.2))
  exact hh.fst.sub (hh.snd.inner (𝕜 := ℝ) continuous_fst)


theorem wi (f g : Test) : Integrable (w f g) μ := by
  have h1 : Integrable (fun u : Space => (1:ℂ)) area := integrable_const _
  have h2 : Integrable (fun x : ST => conj (f x)) volume := by
    apply (f.integrable (μ := volume)).norm.mono'
      (Complex.continuous_conj.comp f.continuous).aestronglyMeasurable
    exact Eventually.of_forall fun x => (Complex.norm_conj _).le
  have h3 : Integrable (⇑g) volume := g.integrable
  simpa only [one_mul] using h1.mul_prod (h2.mul_prod h3)

theorem support_bound {f g : Test} {R : ℝ} (h : BoundedPair f g R) :
    ∀ᵐ z ∂μ, w f g z ≠ 0 → |D z| ≤ R := by
  have hh : ∀ᵐ z ∂μ, ‖z.1‖ = 1 :=
    Measure.quasiMeasurePreserving_fst.ae area_support
  filter_upwards [hh] with ⟨u,x,y⟩ hu hw
  change conj (f x) * g y ≠ 0 at hw
  have h1 : f x ≠ 0 := fun he => hw (by rw [he,map_zero,zero_mul])
  have h2 : g y ≠ 0 := fun he => hw (by rw [he,mul_zero])
  change ‖u‖ = 1 at hu
  refine (abs_sub _ _).trans (le_trans ?_ (h x y h1 h2))
  exact add_le_add le_rfl (by simpa [hu] using abs_real_inner_le_norm (spatial x - spatial y) u)

theorem bounded_exists (f g : Test) (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
    ∃ R, 0 < R ∧ BoundedPair f g R := by
  let d := fun p : ST × ST => |(coord p.1 p.2).1| + ‖(coord p.1 p.2).2‖
  have hc : Continuous d := coord_cont.fst.abs.add coord_cont.snd.norm
  obtain ⟨C,hC⟩ := (hf.prod hg).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|C|+1,by positivity,fun x y hx hy => ?_⟩
  have hxy := hC (x,y) ⟨subset_tsupport _ hx,subset_tsupport _ hy⟩
  exact (le_abs_self (d (x,y))).trans ((Real.norm_eq_abs _ ▸ hxy : |d (x,y)| ≤ C).trans
    ((le_abs_self _).trans (by linarith)))

theorem act_sum {f g : Test} {R : ℝ} (hr : BoundedPair f g R)
    {ι : Type} [Countable ι] {v : ι → ℝ → ℂ} {k : ℝ → ℂ} {M : ι → ℝ}
    (hc : ∀ i, Measurable (v i)) (hm : Summable M)
    (hb : ∀ i t, |t| ≤ R → ‖v i t‖ ≤ M i)
    (hs : ∀ t, |t| ≤ R → HasSum (fun i => v i t) (k t)) :
    HasSum (fun i => act f g (v i)) (act f g k) := by
  refine hasSum_integral_of_dominated_convergence
    (F := fun i z => w f g z * v i (D z)) (fun i z => ‖w f g z‖ * M i) ?_ ?_
    (Eventually.of_forall fun z => hm.mul_left _) ?_ ?_
  · exact fun i => (wi f g).aestronglyMeasurable.mul
      ((hc i).comp D_cont.measurable).aestronglyMeasurable
  · intro i
    filter_upwards [support_bound hr] with z hz
    by_cases h : w f g z = 0
    · simp [h]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _ _ (hz h)) (norm_nonneg _)
  · simp only [tsum_mul_left]
    exact (wi f g).norm.mul_const _
  · filter_upwards [support_bound hr] with z hz
    by_cases h : w f g z = 0
    · simp [h,hasSum_zero]
    exact (hs _ (hz h)).mul_left _


theorem act_int {f g : Test} {R : ℝ} (hr : BoundedPair f g R)
    {k : ℝ → ℂ} (hk : Measurable k) {C : ℝ} (hb : ∀ t, |t| ≤ R → ‖k t‖ ≤ C) :
    Integrable (fun z => w f g z * k (D z)) μ := by
  apply ((wi f g).norm.mul_const C).mono' ((wi f g).aestronglyMeasurable.mul
    (hk.comp D_cont.measurable).aestronglyMeasurable)
  filter_upwards [support_bound hr] with z hz
  by_cases h : w f g z = 0
  · simp [h]
  rw [Pi.mul_apply,Function.comp_apply,norm_mul]
  exact mul_le_mul_of_nonneg_left (hb _ (hz h)) (norm_nonneg _)

theorem act_bound {f g : Test} {R : ℝ} (hr : BoundedPair f g R)
    {k : ℝ → ℂ} {C : ℝ} (hb : ∀ t, |t| ≤ R → ‖k t‖ ≤ C) :
    ‖act f g k‖ ≤ (∫ z, ‖w f g z‖ ∂μ) * C := by
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le ((wi f g).norm.mul_const C)
  filter_upwards [support_bound hr] with z hz
  by_cases h : w f g z = 0
  · simp [h]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb _ (hz h)) (norm_nonneg _)

theorem act_lim {f g : Test} {R : ℝ} (hr : BoundedPair f g R)
    {k : ℝ → ℂ} {v : ℝ → ℝ → ℂ} {C : ℝ}
    (hm : ∀ b, 0 < b → Measurable (v b))
    (hb : ∀ b, 0 < b → ∀ t, |t| ≤ R → ‖v b t‖ ≤ C)
    (hl : ∀ t, |t| ≤ R → Tendsto (fun b => v b t) (𝓝[>] 0) (𝓝 (k t))) :
    Tendsto (fun b => act f g (v b)) (𝓝[>] 0) (𝓝 (act f g k)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun b z => w f g z * v b (D z)) (fun z => ‖w f g z‖ * C)
      ?_ ?_ ((wi f g).norm.mul_const C) ?_
  · filter_upwards [self_mem_nhdsWithin] with b (h : 0 < b)
    exact (wi f g).aestronglyMeasurable.mul
      ((hm b h).comp D_cont.measurable).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with b (h : 0 < b)
    filter_upwards [support_bound hr] with z hz
    by_cases h0 : w f g z = 0
    · simp [h0]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _ h _ (hz h0)) (norm_nonneg _)
  · filter_upwards [support_bound hr] with z hz
    by_cases h : w f g z = 0
    · simp [h]
    exact tendsto_const_nhds.mul (hl _ (hz h))


def phase (T : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (-2 * Real.pi * (n:ℂ) * Complex.I * ((t/T:ℝ):ℂ))

theorem phase_norm (T : ℝ) (n : ℕ) (t : ℝ) : ‖phase T n t‖ = 1 := by
  simp [phase,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem phase_add (T : ℝ) (n : ℕ) (t s : ℝ) :
    phase T n (t + s) = phase T n t * phase T n s := by
  rw [phase,phase,phase,add_div,Complex.ofReal_add,mul_add,Complex.exp_add]

def wave (T : ℝ) (n : ℕ) (u : Space) (x : ST) :=
  Complex.exp (((-2 * Real.pi * inner (𝕜 := ℝ) x (momentum T n u) : ℝ):ℂ) * Complex.I)

theorem dot_mom (T : ℝ) (n : ℕ) (u : Space) (x : ST) :
    inner (𝕜 := ℝ) x (momentum T n u) =
    (-(x 0) + inner (𝕜 := ℝ) (spatial x) u) * (n/T) := by
  calc
    _ = inner (𝕜 := ℝ) (event (x 0) (spatial x)) (momentum T n u) := by rw [event_spatial]
    _ = _ := by rw [momentum,event_inner,real_inner_smul_right]; ring

theorem phase_D (T : ℝ) (n : ℕ) (u : Space) (x y : ST) :
    phase T n (D (u,x,y)) = conj (wave T n u x) * wave T n u y := by
  unfold phase wave
  rw [← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp only [D,ray,coord,inner_sub_left,dot_mom,map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

def pairShell (T : ℝ) (f g : Test) (n : ℕ) : ℂ :=
  ∫ u, conj (transform T f n u) * transform T g n u ∂area

theorem phase_pair {f g : Test} {R : ℝ} (hr : BoundedPair f g R)
    (T : ℝ) (n : ℕ) :
    (alpha T n : ℂ)^2 * act f g (phase T n) = pairShell T f g n := by
  have hi := act_int hr (show Measurable (phase T n) by unfold phase; fun_prop)
    (C := 1) (fun t _ => (phase_norm T n t).le)
  unfold act μ
  rw [integral_prod _ hi,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall (fun u => ?_)
  have he : (fun p : ST × ST => w f g (u,p) * phase T n (D (u,p))) =
      (fun p : ST × ST => conj (wave T n u p.1 * f p.1) * (wave T n u p.2 * g p.2)) := by
    funext ⟨x,y⟩
    rw [phase_D,w,map_mul]
    ring
  dsimp only
  rw [he,integral_prod_mul (fun x => conj (wave T n u x * f x)) (fun y => wave T n u y * g y),
    integral_conj,transform_integral,transform_integral,map_mul,Complex.conj_ofReal]
  unfold wave
  ring


def damp (T ε : ℝ) (n : ℕ) := Real.exp (-2 * Real.pi * n * (ε/T))

def shellTerm (T ε d : ℝ) (i : ℕ) (t : ℝ) : ℂ :=
  ((damp T ε (i+1) : ℂ) * phase T (i+1) d * (alpha T (i+1) : ℂ)^2) * phase T (i+1) t

def abel (T ε d : ℝ) (t : ℝ) := ∑' i : ℕ, shellTerm T ε d i t

def shifted (T d : ℝ) (f g : Test) :=
  ∑' i : ℕ, phase T (i+1) d * pairShell T f g (i+1)

theorem shifted_zero {T : ℝ} (hT : 0 < T) (f g : Test) : shifted T 0 f g = vacuum hT f g := by
  have hh : HasSum (fun i : ℕ => pairShell T f g (i+1)) (vacuum hT f g) :=
    W_sum area hT f g
  simpa [shifted,phase] using hh.tsum_eq

theorem pair_summable {T : ℝ} (hT : 0 < T) (f g : Test) :
    Summable (fun i : ℕ => ‖pairShell T f g (i+1)‖) :=
  (W_sum area hT f g).summable.norm

theorem abel_pair {f g : Test} {R : ℝ} (hr : BoundedPair f g R)
    {T ε : ℝ} (hT : 0 < T) (d : ℝ)
    (hs : Summable fun i : ℕ => ((i+1:ℕ):ℝ) * damp T ε (i+1)) :
    act f g (abel T ε d) =
      ∑' i : ℕ, (damp T ε (i+1) : ℂ) * phase T (i+1) d * pairShell T f g (i+1) := by
  have hn (i : ℕ) (t : ℝ) :
      ‖shellTerm T ε d i t‖ = ((i+1:ℕ):ℝ) * damp T ε (i+1) * (1/(4*Real.pi*T^2)) := by
    have hp : 0 < damp T ε (i+1) := Real.exp_pos _
    simp only [shellTerm,norm_mul,phase_norm,mul_one,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hp,sq_abs,alpha_sq hT]
    have hh := Real.pi_pos
    field_simp
    ring
  have hh := act_sum (v := shellTerm T ε d) (k := abel T ε d) hr
    (by intro i; unfold shellTerm phase; fun_prop)
    (hs.mul_right (1/(4*Real.pi*T^2))) (fun i t _ => (hn i t).le)
    (fun t _ => (Summable.of_norm_bounded _ (hs.mul_right (1/(4*Real.pi*T^2)))
      (fun i => (hn i t).le)).hasSum)
  rw [← hh.tsum_eq]
  apply tsum_congr
  intro i
  rw [← phase_pair hr,← mul_assoc]
  unfold act shellTerm
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun z => by ring)

theorem abel_limit {f g : Test} {R : ℝ} (hr : BoundedPair f g R)
    {T : ℝ} (hT : 0 < T) (d : ℝ)
    (hs : ∀ ε : ℝ, 0 < ε → Summable fun i : ℕ => ((i+1:ℕ):ℝ) * damp T ε (i+1)) :
    Tendsto (fun ε => act f g (abel T ε d)) (𝓝[>] 0) (𝓝 (shifted T d f g)) := by
  apply Tendsto.congr' _ (tendsto_tsum_of_dominated_convergence
    (f := fun ε (i : ℕ) => (damp T ε (i+1) : ℂ) * phase T (i+1) d * pairShell T f g (i+1))
    (pair_summable hT f g) ?_ ?_)
  · filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
    exact (abel_pair hr hT d (hs ε he)).symm
  · intro i
    have h : Continuous (fun ε => (damp T ε (i+1) : ℂ) * phase T (i+1) d *
        pairShell T f g (i+1)) := by unfold damp; fun_prop
    simpa [ContinuousWithinAt,damp] using h.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  · filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
    intro i
    have hp : 0 < damp T ε (i+1) := Real.exp_pos _
    rw [norm_mul,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) Real.pi_pos.le) (by positivity)) (by positivity)))

def coeff : ℝ := (4*Real.pi)⁻¹ * ((2*Real.pi)^2)⁻¹
theorem coeff_pos : 0 < coeff := by unfold coeff; positivity

/-- Angular integrand of the massless Minkowski vacuum, epsilon prescription.
    The time coordinate appears as t - i epsilon. -/
def reg (ε t : ℝ) : ℂ := (coeff:ℂ) / ((ε:ℂ) + Complex.I * (t:ℂ))^2
def image (T ε d : ℝ) (a : ℤ) (t : ℝ) : ℂ := reg ε (t+d+a*T)
def images (T ε d t : ℝ) := ∑' a : ℤ, image T ε d a t

theorem reg_meas (ε : ℝ) : Measurable (reg ε) := by unfold reg; fun_prop

theorem image_meas (T ε d : ℝ) (a : ℤ) : Measurable (image T ε d a) :=
  (reg_meas ε).comp (show Measurable (fun t : ℝ => t+d+a*T) by fun_prop)

theorem reg_le (ε t : ℝ) {c : ℝ} (hc : 0 < c) (h : c ≤ |t| ∨ c ≤ |ε|) :
    ‖reg ε t‖ ≤ coeff / c^2 := by
  let z := (ε:ℂ) + Complex.I * (t:ℂ)
  have hz : c ≤ ‖z‖ := by
    rcases h with h|h
    · apply le_trans _ (Complex.abs_im_le_norm z)
      simpa [z] using h
    · apply le_trans _ (Complex.abs_re_le_norm z)
      simpa [z] using h
  rw [reg,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos coeff_pos]
  exact div_le_div_of_nonneg_left coeff_pos.le (by positivity) (pow_le_pow_left₀ hc.le hz _)

theorem reg_lim {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun ε => reg ε t) (𝓝[>] 0) (𝓝 (reg 0 t)) := by
  have hz : ((0:ℝ):ℂ) + Complex.I * (t:ℂ) ≠ 0 := by simp [ht]
  have hc : ContinuousAt (fun ε => reg ε t) 0 := by
    unfold reg
    exact continuousAt_const.div (by fun_prop) (pow_ne_zero _ hz)
  exact hc.continuousWithinAt

def decayMajor (δ : ℝ) (a : ℤ) : ℝ := coeff / δ^2 * (1/(a:ℝ)^2)

theorem decay_sum (δ : ℝ) : Summable (decayMajor δ) :=
  (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_left _

theorem far_image {δ T R d : ℝ} {a : ℤ} (ha : a ≠ 0) (hδ : 0 < δ)
    (h : R + |d| ≤ |(a:ℝ)| * (T-δ)) (ε t : ℝ) (ht : |t| ≤ R) :
    ‖image T ε d a t‖ ≤ decayMajor δ a := by
  have ha' : (a:ℝ) ≠ 0 := by exact_mod_cast ha
  have hT : 0 < T := by
    by_contra! hu
    nlinarith [abs_nonneg t,abs_pos.mpr ha', abs_nonneg d]
  have hh := abs_sub (t+d+a*T) (t+d)
  rw [add_sub_cancel_left,abs_mul,abs_of_pos hT] at hh
  have hk : |(a:ℝ)| * δ ≤ |t+d+a*T| := by nlinarith [abs_add_le t d]
  apply (reg_le ε _ (by positivity) (Or.inl hk)).trans
  rw [mul_pow,sq_abs,decayMajor]
  exact le_of_eq (by ring)

theorem eventually_far {T : ℝ} (hT : 0 < T) (R d : ℝ) :
    ∀ᶠ a : ℤ in cofinite, a ≠ 0 ∧ R + |d| ≤ |(a:ℝ)| * (T-T/2) := by
  have hδ : 0 < T - T/2 := by linarith
  have ht : Tendsto (fun a : ℤ => |(a:ℝ)|) cofinite atTop := by
    simpa only [Function.comp_def,Real.norm_eq_abs] using
      (tendsto_norm_cocompact_atTop (E := ℝ)).comp Int.tendsto_coe_cofinite
  filter_upwards [ht.eventually (eventually_ge_atTop ((R + |d|) / (T-T/2))),
    ht.eventually (eventually_gt_atTop 0)] with a ha h
  exact ⟨fun he => by simp [he] at h, (div_le_iff₀ hδ).mp ha⟩


theorem image_major {T ε : ℝ} (hT : 0 < T) (he : 0 < ε) (R d : ℝ) :
    ∃ M : ℤ → ℝ, Summable M ∧ ∀ a t, |t| ≤ R → ‖image T ε d a t‖ ≤ M a := by
  let P := fun a : ℤ => a ≠ 0 ∧ R + |d| ≤ |(a:ℝ)| * (T-T/2)
  let M := fun a => if P a then decayMajor (T/2) a else coeff / ε^2
  refine ⟨M, (decay_sum (T/2)).congr_cofinite ?_, fun a t ht => ?_⟩
  · filter_upwards [eventually_far hT R d] with a ha
    exact (if_pos ha).symm
  · unfold M
    split
    · next h => exact far_image h.1 (by positivity) h.2 ε t ht
    · exact reg_le ε _ he (Or.inr (le_abs_self _))

theorem images_sum {f g : Test} {R : ℝ} (hr : BoundedPair f g R)
    {T ε : ℝ} (hT : 0 < T) (he : 0 < ε) (d : ℝ) :
    HasSum (fun a => act f g (image T ε d a)) (act f g (images T ε d)) := by
  obtain ⟨M,hm,hb⟩ := image_major hT he R d
  exact act_sum hr (image_meas T ε d) hm hb (fun t ht =>
    (Summable.of_norm_bounded _ hm (fun i => hb i t ht)).hasSum)

def other (T ε d : ℝ) (a : ℤ) (t : ℝ) : ℂ := if a = 0 then 0 else image T ε d a t
def tailK (T ε d t : ℝ) := ∑' a : ℤ, other T ε d a t

theorem other_bound {R T d : ℝ} (h : R+|d| < T) (ε : ℝ)
    (a : ℤ) (t : ℝ) (ht : |t| ≤ R) :
    ‖other T ε d a t‖ ≤ decayMajor (T-(R+|d|)) a := by
  by_cases ha : a = 0
  · simp [ha,other,decayMajor]
  rw [other, if_neg ha]
  apply far_image ha (sub_pos.mpr h) _ ε t ht
  have h0 : 0 < |a| := abs_pos.mpr ha
  have h1 : (1:ℝ) ≤ |(a:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |a| by omega)
  rw [sub_sub_cancel]
  exact le_mul_of_one_le_left (by linarith [abs_nonneg t,abs_nonneg d]) h1

theorem other_meas (T ε d : ℝ) (a : ℤ) : Measurable (other T ε d a) := by
  unfold other
  by_cases ha : a = 0
  · simp [ha]
  simpa [other,ha] using image_meas T ε d a

theorem other_sum {R T d : ℝ} (h : R+|d| < T) (ε t : ℝ) (ht : |t| ≤ R) :
    HasSum (fun a => other T ε d a t) (tailK T ε d t) :=
  (Summable.of_norm_bounded _ (decay_sum _) (fun a => other_bound h ε a t ht)).hasSum

theorem other_limit {R T d : ℝ} (h : R+|d| < T) (t : ℝ) (ht : |t| ≤ R) :
    Tendsto (fun ε => tailK T ε d t) (𝓝[>] 0) (𝓝 (tailK T 0 d t)) := by
  refine tendsto_tsum_of_dominated_convergence
    (f := fun ε a => other T ε d a t) (decay_sum (T-(R+|d|))) ?_
      (Eventually.of_forall (fun ε a => other_bound h ε a t ht))
  intro a
  by_cases ha : a = 0
  · simp [ha,other,act]
  have hT : 0 < T := by linarith [abs_nonneg t, abs_nonneg d]
  have hz : t+d+a*T ≠ 0 := by
    have hx := local_images hT (s := t+d) (x := 0) (by rw [norm_zero]; linarith [abs_add_le t d]) ha
    rw [norm_zero] at hx
    exact abs_pos.mp hx
  simp only [other,if_neg ha,image]
  exact reg_lim hz

theorem tail_meas {T : ℝ} (hT : 0 < T) (ε d : ℝ) : Measurable (tailK T ε d) := by
  apply measurable_of_tendsto_metrizable' (f := fun s : Finset ℤ => fun t =>
    ∑ a ∈ s, other T ε d a t) atTop
  · intro s
    exact Finset.measurable_sum _ (fun i _ => other_meas T ε d i)
  · apply tendsto_pi_nhds.mpr
    intro t
    have hs : Summable (fun a => other T ε d a t) := by
      apply Summable.of_norm_bounded_eventually _ (decay_sum (T/2))
      filter_upwards [eventually_far hT |t| d] with a ha
      rw [other, if_neg ha.1]
      exact far_image ha.1 (by positivity) ha.2 ε t le_rfl
    exact hs.hasSum

theorem tail_dom {R T d : ℝ} (h : R+|d| < T) (ε t : ℝ) (ht : |t| ≤ R) :
    ‖tailK T ε d t‖ ≤ ∑' a, decayMajor (T-(R+|d|)) a :=
  (other_sum h ε t ht).norm_le_of_bounded (decay_sum _).hasSum
    (fun a => other_bound h ε a t ht)

theorem tail_limit {f g : Test} {R T d : ℝ} (hr : BoundedPair f g R) (h : R+|d| < T) (hT : 0 < T) :
    Tendsto (fun ε => act f g (tailK T ε d)) (𝓝[>] 0) (𝓝 (act f g (tailK T 0 d))) :=
  act_lim hr (fun ε _ => tail_meas hT ε d) (fun ε _ => tail_dom h ε) (other_limit h)

theorem split_images {f g : Test} {R T d : ℝ} (hr : BoundedPair f g R) (h : R+|d| < T)
    (hT : 0 < T) {ε : ℝ} (he : 0 < ε) :
    act f g (images T ε d) = act f g (fun t => reg ε (t+d)) + act f g (tailK T ε d) := by
  have hs := act_sum (k := tailK T ε d) hr (other_meas T ε d)
    (decay_sum _) (other_bound h ε) (other_sum h ε)
  have hz := hasSum_ite_eq (0:ℤ) (act f g (fun t => reg ε (t+d)))
  apply (images_sum hr hT he d).unique
  apply (hz.add hs).congr_fun
  intro a
  by_cases ha : a = 0
  · simp [ha,other,image,act]
  · simp only [if_neg ha,zero_add]
    congr 1
    funext t
    rw [other,if_neg ha]


theorem exp_moment {a : ℂ} (ha : a.re < 0) :
    (∫ x : ℝ in Set.Ioi 0, (x:ℂ) * Complex.exp (a * x)) = (a^2)⁻¹ := by
  have h : a ≠ 0 := by intro hx; simp [hx] at ha
  have hd (x : ℝ) (_ : x ∈ Set.Ici 0) :
      HasDerivAt (fun t : ℝ => ((t:ℂ) / a - (a^2)⁻¹) * Complex.exp (a*t))
        ((x:ℂ) * Complex.exp (a*x)) x := by
    have hx := Complex.ofRealCLM.hasDerivAt (x := x)
    convert ((hx.div_const a).sub_const ((a^2)⁻¹)).mul ((hx.const_mul a).cexp) using 1
    simp
    field_simp
    ring
  have hi : IntegrableOn (fun x : ℝ => (x:ℂ) * Complex.exp (a * x)) (Set.Ioi 0) := by
    have hi := integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := 1) (p := 1) (by norm_num) le_rfl (neg_pos.mpr ha)
    apply Integrable.mono' hi (Continuous.aestronglyMeasurable (by fun_prop))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    simp [Complex.norm_exp,abs_of_pos hx]
  have ht : Tendsto (fun x : ℝ => (x:ℂ) * Complex.exp (a*x)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hh := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-a.re) (by linarith)
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp [Complex.norm_exp,abs_of_pos hx]
  have he : Tendsto (fun x : ℝ => Complex.exp (a*x)) atTop (𝓝 0) := by
    simpa [Complex.tendsto_exp_nhds_zero_iff] using tendsto_const_nhds.neg_mul_atTop ha tendsto_id
  have hv : Tendsto (fun x : ℝ => ((x:ℂ)/a-(a^2)⁻¹) * Complex.exp (a*x)) atTop (𝓝 0) := by
    have hv' := (ht.div_const a).sub (he.const_mul ((a^2)⁻¹))
    simp only [zero_div,mul_zero,sub_zero] at hv'
    apply hv'.congr'
    exact Eventually.of_forall (fun x => by ring)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hv]
  simp

def pulse (b y x : ℝ) : ℂ := ((max x 0 : ℝ):ℂ) *
  Complex.exp (-2 * Real.pi * (x:ℂ) * ((b:ℂ) + Complex.I * (y:ℂ)))

theorem pulse_fourier {b : ℝ} (hb : 0 < b) (y r : ℝ) :
    𝓕 (pulse b y) r =
      ((2 * Real.pi : ℂ)^2)⁻¹ / ((b:ℂ) + Complex.I * ((y:ℂ) + (r:ℂ)))^2 := by
  let a := -2 * (Real.pi:ℂ) * ((b:ℂ) + Complex.I * ((y:ℂ) + (r:ℂ)))
  have ha : a.re < 0 := by
    simp [a,Complex.mul_re,Complex.mul_im]
    positivity
  rw [Real.fourierIntegral_eq']
  have he : (fun x : ℝ => Complex.exp (((-2*Real.pi*inner (𝕜 := ℝ) x r:ℝ):ℂ)*Complex.I)
      • pulse b y x) = (Set.Ioi (0:ℝ)).indicator (fun x : ℝ => (x:ℂ)*Complex.exp (a*x)) := by
    funext x
    by_cases h : 0 < x
    · rw [Set.indicator_of_mem (show x ∈ Set.Ioi (0:ℝ) from h), pulse,max_eq_left h.le,smul_eq_mul,mul_left_comm,← Complex.exp_add]
      congr 2
      rw [RCLike.inner_apply,conj_trivial]
      unfold a
      push_cast
      ring
    · simp [Set.indicator,pulse,max_eq_right (le_of_not_gt h),h]
  rw [he,integral_indicator measurableSet_Ioi,exp_moment ha]
  unfold a
  rw [mul_pow,neg_mul,neg_sq, mul_inv_rev,div_eq_mul_inv,mul_comm]


theorem pulse_decay {b : ℝ} (hb : 0 < b) (y : ℝ) :
    pulse b y =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2:ℝ))) := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 (2*Real.pi*b) (by positivity)
  have hn : Tendsto (fun x : ℝ => |x|) (cocompact ℝ) atTop := by
    simpa only [Real.norm_eq_abs] using (tendsto_norm_cocompact_atTop (E := ℝ))
  refine isBigO_iff.mpr ⟨1,?_⟩
  filter_upwards [(ht.comp hn).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with x hx
  by_cases h : 0 < x
  · change |x| ^ (3:ℝ) * Real.exp (-(2*Real.pi*b) * |x|) < 1 at hx
    rw [abs_of_pos h,show (3:ℝ) = ((3:ℕ):ℝ) from by norm_num,Real.rpow_natCast] at hx
    rw [pulse,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,max_eq_left h.le,
      abs_of_pos h,Real.rpow_neg h.le,Real.rpow_two,Real.norm_eq_abs,abs_of_pos (by positivity),
      one_mul,← one_div,le_div_iff₀ (by positivity)]
    have he : (-2 * (Real.pi:ℂ) * (x:ℂ) * ((b:ℂ)+Complex.I*(y:ℂ))).re =
        -(2*Real.pi*b) * x := by simp [Complex.mul_re,Complex.mul_im]; ring
    rw [he]
    exact le_trans (le_of_eq (by ring : x * Real.exp (-(2*Real.pi*b) * x) * x^2 =
        x^3 * Real.exp (-(2*Real.pi*b) * x))) hx.le
  · simp [pulse, max_eq_right (le_of_not_gt h)]

theorem ray_norm_summable {b : ℝ} (hb : 0 < b) :
    Summable fun i : ℕ => ((i+1:ℕ):ℝ) * Real.exp (-2 * Real.pi * ((i+1:ℕ):ℝ) * b) := by
  have hr : ‖Real.exp (-2*Real.pi*b)‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos) hb
  apply (summable_nat_add_iff (f := fun n : ℕ => (n:ℝ) * Real.exp (-2*Real.pi*n*b)) 1).mpr
  apply (summable_pow_mul_geometric_of_norm_lt_one 1 hr).congr
  intro n
  rw [pow_one,← Real.exp_nat_mul]
  congr 2
  ring

theorem poisson_image {b : ℝ} (hb : 0 < b) (y : ℝ) :
    HasSum (fun a : ℤ => ((2 * Real.pi : ℂ)^2)⁻¹ / ((b:ℂ) +
      Complex.I * ((y:ℂ) + (a:ℂ)))^2)
    (∑' i : ℕ, ((i+1:ℕ):ℂ) * Complex.exp (-2 * Real.pi * ((i+1:ℕ):ℂ) *
      ((b:ℂ) + Complex.I * (y:ℂ)))) := by
  have hs : Summable (fun a : ℤ => 𝓕 (pulse b y) (a:ℝ)) := by
    obtain ⟨M,hM,hb'⟩ := image_major one_pos hb 0 y
    apply ((Summable.of_norm_bounded (f := fun a => image 1 b y a 0) M hM (fun a => hb' a 0 (by simp))).mul_left
      (4*(Real.pi:ℂ))).congr
    intro a
    rw [pulse_fourier hb]
    unfold image reg coeff
    have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    push_cast
    rw [zero_add,mul_one,← mul_div_assoc,← mul_assoc,mul_inv_cancel₀ (mul_ne_zero (by norm_num) hpi),one_mul]
  have hp := Real.tsum_eq_tsum_fourierIntegral_of_rpow_decay_of_summable
    (show Continuous (pulse b y) by unfold pulse; fun_prop) one_lt_two (pulse_decay hb y) hs 0
  simp only [zero_add,AddCircle.coe_zero,fourier_apply,smul_zero,AddCircle.toCircle_zero,
    Circle.coe_one,mul_one] at hp
  have hinj : Function.Injective (fun i : ℕ => ((i+1:ℕ):ℤ)) := by
    intro i j h; simp at h; exact h
  have hzero : ∀ a : ℤ, a ∉ Set.range (fun i : ℕ => ((i+1:ℕ):ℤ)) →
      pulse b y (a:ℝ) = 0 := by
    intro a ha
    have h : a ≤ 0 := by
      by_contra! hh
      exact ha ⟨a.toNat-1,by dsimp; omega⟩
    simp [pulse,max_eq_right (show (a:ℝ) ≤ 0 by exact_mod_cast h)]
  have hsub : Function.support (fun a : ℤ => pulse b y (a:ℝ)) ⊆
      Set.range (fun i : ℕ => ((i+1:ℕ):ℤ)) :=
    fun a h => Classical.byContradiction fun hn => h (hzero a hn)
  rw [← hinj.tsum_eq hsub] at hp
  have hsum := hs.hasSum
  rw [← hp] at hsum
  have he (i : ℕ) : max ((i:ℝ)+1) 0 = i+1 := max_eq_left (by positivity)
  simp only [pulse_fourier hb] at hsum
  simpa [pulse,he] using hsum


theorem image_abel {T ε : ℝ} (hT : 0 < T) (he : 0 < ε) (d : ℝ) :
    images T ε d = abel T ε d := by
  funext t
  let b := ε/T
  let y := (t+d)/T
  let A := ((4*Real.pi*(T:ℂ)^2)⁻¹ : ℂ)
  have ht : (T:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hh : HasSum (fun a : ℤ => image T ε d a t)
      (A * ∑' i : ℕ, ((i+1:ℕ):ℂ) *
        Complex.exp (-2 * Real.pi * ((i+1:ℕ):ℂ) * ((b:ℂ) + Complex.I * (y:ℂ)))) := by
    apply ((poisson_image (div_pos he hT) y).mul_left A).congr_fun
    intro a
    have ha : (b:ℂ) + Complex.I * ((y:ℂ)+(a:ℂ)) =
        ((ε:ℂ) + Complex.I * (((t+d+a*T:ℝ)):ℂ)) / T := by
      unfold b y
      push_cast
      field_simp
    symm
    change A * (((2 * Real.pi : ℂ)^2)⁻¹ / ((b:ℂ) + Complex.I * ((y:ℂ) + (a:ℂ)))^2) = _
    rw [ha, div_pow,div_div_eq_mul_div]
    unfold image reg coeff A
    push_cast
    rw [← mul_div_assoc]
    congr 1
    have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    simp only [← one_div]
    field_simp
    ring
  unfold images abel
  rw [hh.tsum_eq,← tsum_mul_left]
  apply tsum_congr
  intro i
  have hp' : A * ((i+1:ℕ):ℂ) = (alpha T (i+1) : ℂ)^2 := by
    have hreal : ((4*Real.pi*T^2)⁻¹ : ℝ) * ((i+1:ℕ):ℝ) = (alpha T (i+1))^2 := by
      rw [alpha_sq hT, inv_mul_eq_div]
      have hpi := Real.pi_pos
      field_simp
      ring
    unfold A
    exact_mod_cast hreal
  have he' : Complex.exp (-2 * Real.pi * ((i+1:ℕ):ℂ) * ((b:ℂ) + Complex.I * (y:ℂ))) =
      (damp T ε (i+1) : ℂ) * phase T (i+1) (t+d) := by
    unfold damp phase b y
    rw [Complex.ofReal_exp,← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← mul_assoc,hp',he',phase_add]
  unfold shellTerm
  ring

theorem images_tendsto {f g : Test} {R : ℝ} (hr : BoundedPair f g R)
    {T : ℝ} (hT : 0 < T) (d : ℝ) :
    Tendsto (fun ε => act f g (images T ε d)) (𝓝[>] 0) (𝓝 (shifted T d f g)) := by
  apply (abel_limit hr hT d (fun ε he => ray_norm_summable (div_pos he hT))).congr'
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
  rw [image_abel hT he]


def wightman (d : ℝ) (f g : Test) : ℂ :=
  limUnder (𝓝[>] 0) (fun ε => act f g (fun t => reg ε (t+d)))

/-- A single image has a distributional limit even when its light cone meets
    the support. Use an auxiliary long period to isolate this image. -/
theorem wightman_limit {f g : Test} {R : ℝ}
    (hr : BoundedPair f g R) (hR : 0 < R) (d : ℝ) :
    Tendsto (fun ε => act f g (fun t => reg ε (t+d))) (𝓝[>] 0) (𝓝 (wightman d f g)) := by
  let S := R + |d| + 1
  have hS : 0 < S := by unfold S; positivity
  have h : R + |d| < S := by unfold S; linarith
  have ht : Tendsto (fun ε => act f g (fun t => reg ε (t+d))) (𝓝[>] 0)
      (𝓝 (shifted S d f g - act f g (tailK S 0 d))) := by
    apply ((images_tendsto hr hS d).sub (tail_limit hr h hS)).congr'
    filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
    rw [split_images hr h hS he,add_sub_cancel_right]
  unfold wightman
  rw [ht.limUnder_eq]
  exact ht

theorem limit_bound {ι : Type} {F : ℝ → ι → ℂ} {G : ι → ℂ} {M : ι → ℝ}
    (hl : ∀ i, Tendsto (fun ε => F ε i) (𝓝[>] 0) (𝓝 (G i)))
    (hm : Summable M) (hb : ∀ᶠ i in cofinite, ∀ ε, 0 < ε → ‖F ε i‖ ≤ M i) :
    Summable G ∧ Tendsto (fun ε => ∑' i, F ε i) (𝓝[>] 0) (𝓝 (∑' i, G i)) := by
  classical
  let S := {i | ¬ ∀ ε, 0 < ε → ‖F ε i‖ ≤ M i}
  have hf : S.Finite := eventually_cofinite.mp hb
  let N := fun i => if i ∈ S then ‖G i‖ + 1 else M i
  have hn : Summable N := hm.congr_cofinite (by
    filter_upwards [hf.eventually_cofinite_nmem] with i hi
    exact (if_neg hi).symm)
  have hu : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, ‖F ε i‖ ≤ N i := by
    have hfin : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i ∈ S, ‖F ε i‖ < ‖G i‖ + 1 := by
      apply (eventually_all_finite hf).mpr
      exact fun i _ => (hl i).norm.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hfin,self_mem_nhdsWithin] with ε he (hε : 0 < ε)
    intro i
    unfold N
    split
    · next h => exact (he i h).le
    · next h =>
      have hx : ∀ ε, 0 < ε → ‖F ε i‖ ≤ M i := not_not.mp h
      exact hx ε hε
  exact ⟨Summable.of_norm_bounded N hn (fun i =>
    le_of_tendsto (hl i).norm (hu.mono (fun _ h => h i))),
    tendsto_tsum_of_dominated_convergence hn hl hu⟩


/-- Ordinary (unordered, absolutely convergent) sum of the individual
    Minkowski boundary values, tested on any compactly supported pair. -/
theorem image_sum {T : ℝ} (hT : 0 < T)
    (f g : Test) (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
    HasSum (fun a : ℤ => wightman (a*T) f g) (vacuum hT f g) := by
  obtain ⟨R,hR,hr⟩ := bounded_exists f g hf hg
  have hl (a : ℤ) : Tendsto (fun ε => act f g (image T ε 0 a)) (𝓝[>] 0)
      (𝓝 (wightman (a*T) f g)) := by
    unfold image
    simpa only [add_zero] using wightman_limit hr hR (a*T)
  have hb := (decay_sum (T/2)).mul_left (∫ z, ‖w f g z‖ ∂μ)
  obtain ⟨ha,ht⟩ := limit_bound (F := fun ε a => act f g (image T ε 0 a)) hl hb (by
    filter_upwards [eventually_far hT R 0] with a h
    exact fun ε _ => act_bound hr (far_image h.1 (by positivity) h.2 ε))
  have hc : Tendsto (fun ε => ∑' a, act f g (image T ε 0 a)) (𝓝[>] 0)
      (𝓝 (vacuum hT f g)) := by
    rw [← shifted_zero hT]
    apply (images_tendsto hr hT 0).congr'
    filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
    exact (images_sum hr hT he 0).tsum_eq.symm
  rw [← tendsto_nhds_unique ht hc]
  exact ha.hasSum

theorem local_split {T : ℝ} (hT : 0 < T)
    {f g : Test} {R : ℝ} (hr : BoundedPair f g R) (hR : 0 < R) (hsz : R < T) :
    vacuum hT f g = wightman 0 f g + act f g (tailK T 0 0) := by
  have h : R+|(0:ℝ)| < T := by simpa using hsz
  rw [← shifted_zero hT]
  apply tendsto_nhds_unique (images_tendsto hr hT 0)
  apply ((wightman_limit hr hR 0).add (tail_limit hr h hT)).congr'
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
  exact (split_images hr h hT he).symm


theorem reg_integral {ε : ℝ} (he : 0 < ε) (t : ℝ) :
    reg ε t = (coeff:ℂ) * ∫ r : ℝ in Set.Ioi 0,
      (r:ℂ) * Complex.exp (-((ε:ℂ) + Complex.I * (t:ℂ)) * r) := by
  rw [exp_moment (by simp [he]),neg_sq,reg,div_eq_mul_inv]

theorem periodic_image_sum {T : ℝ} (hT : 0 < T) (f g : Test)
    (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
    HasSum (fun a : ℤ => wightman (a*T) f g)
      (periodicW hT (project T f) (project T g)) :=
  image_sum hT f g hf hg

#print axioms periodic_image_sum
#print axioms reg_integral

#print axioms act_sum
#print axioms phase_pair
#print axioms abel_limit
#print axioms exp_moment
#print axioms pulse_fourier
#print axioms poisson_image
#print axioms image_abel
#print axioms images_tendsto
#print axioms tail_limit
#print axioms wightman_limit
#print axioms image_sum
#print axioms local_split

end Detector.Shell
end
