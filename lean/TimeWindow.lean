import Detector
import RayAnalytic

/-! Exact and approximate timing. A finite spectral expansion is an explicit
input. The result does not assume that a general infinite-dimensional or
nonanalytic readout admits one. The narrow peak estimate is per period. -/
open Filter Topology Set
noncomputable section
namespace Detector.TimeWindow

section Unique
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : ℝ → E} {a b : ℝ}

/-- An exact interval of agreement of analytic signals forces equality. -/
theorem analytic_agreement (hf : AnalyticOnNhd ℝ f univ) (hg : AnalyticOnNhd ℝ g univ)
    (hab : a < b) (h : ∀ t ∈ Ioo a b, f t = g t) : f = g := by
  obtain ⟨x,hx,hy⟩ := exists_between hab
  apply hf.eq_of_eventuallyEq hg (z₀ := x)
  filter_upwards [Ioo_mem_nhds hx hy] with t ht
  exact h t ht

theorem no_strict_pulse (hf : AnalyticOnNhd ℝ f univ)
    (hab : a < b) (hoff : ∀ t ∈ Ioo a b, f t = 0) (hon : ∃ t, f t ≠ 0) :
    False := by
  obtain ⟨t,ht⟩ := hon
  exact ht (congrFun (analytic_agreement hf analyticOnNhd_const hab hoff) t)

end Unique

/-- Energy k in angular units; ℏ = 1. -/
def mode (k t : ℝ) := Complex.exp ((-(k:ℂ) * Complex.I) * (t:ℂ))

theorem analytic_mode (k : ℝ) : AnalyticOnNhd ℝ (mode k) univ := by
  intro x _
  have h : AnalyticAt ℝ (fun t : ℝ => (-(k:ℂ)*Complex.I)*(t:ℂ)) x :=
    analyticAt_const.fun_mul (Complex.ofRealCLM.analyticAt x)
  exact (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp h

section Spectrum
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Includes finite sums of complex matrix elements and vector orbits.
The frequencies may also be energy differences. -/
def FiniteSpectrum (f : ℝ → E) : Prop :=
  ∃ (n : ℕ) (ω : ℕ → ℝ) (v : ℕ → E),
    ∀ t, f t = ∑ k ∈ Finset.range n, mode (ω k) t • v k

theorem spectrum_analytic {f : ℝ → E} (h : FiniteSpectrum f) :
    AnalyticOnNhd ℝ f univ := by
  obtain ⟨n,ω,v,he⟩ := h
  rw [funext he]
  intro t _
  exact Finset.analyticAt_sum (f := fun k s => mode (ω k) s • v k) _ fun k _ =>
    ((analytic_mode (ω k)) t (mem_univ _)).fun_smul analyticAt_const

theorem program_agreement {f g : ℝ → E} (hf : FiniteSpectrum f)
    (hg : FiniteSpectrum g) {a b : ℝ} (hab : a < b)
    (hh : ∀ t ∈ Ioo a b, f t = g t) : f = g :=
  analytic_agreement (spectrum_analytic hf) (spectrum_analytic hg) hab hh

theorem no_finite_pulse {f : ℝ → E} (hf : FiniteSpectrum f) {a b : ℝ} (hab : a < b)
    (hoff : ∀ t ∈ Ioo a b, f t = 0) (hon : ∃ t, f t ≠ 0) : False :=
  no_strict_pulse (spectrum_analytic hf) hab hoff hon
end Spectrum

/-- Amplitude of a finite binomial spectral comb with levels 0,...,n. -/
def comb (n : ℕ) (s t : ℝ) := ((mode 1 (t-s) + 1)/2)^n

theorem mode_translate (s t : ℝ) (k : ℕ) :
    mode 1 (t-s)^k = mode k t * mode k (-s) := by
  unfold mode
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  push_cast
  ring_nf

theorem comb_sum (n : ℕ) (s t : ℝ) :
    comb n s t = ∑ k ∈ Finset.range (n+1),
      mode k t * (mode k (-s) * ((n.choose k : ℂ) / 2^n)) := by
  rw [comb,div_pow,add_pow,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [mode_translate,one_pow]
  ring

theorem comb_spectrum (n : ℕ) (s : ℝ) : FiniteSpectrum (comb n s) :=
  ⟨n+1,fun k => k,fun k => mode k (-s) * ((n.choose k : ℂ) / 2^n),
    fun t => comb_sum n s t⟩

theorem comb_readout (n : ℕ) (s t : ℝ) :
    ‖comb n s t‖^2 = ((1 + Real.cos (t-s))/2)^n := by
  have hmode (u : ℝ) : mode 1 u = Complex.exp (((-u:ℝ):ℂ) * Complex.I) := by
    unfold mode
    push_cast
    ring_nf
  have hgate (u : ℝ) : ‖(mode 1 u + 1)/2‖^2 = (1 + Real.cos u)/2 := by
    rw [norm_div,div_pow,Complex.sq_norm,Complex.normSq_add,hmode,
      Complex.normSq_eq_norm_sq,Complex.norm_exp_ofReal_mul_I,
      Complex.normSq_one,map_one,mul_one,Complex.exp_ofReal_mul_I_re,Real.cos_neg]
    norm_num
    ring
  rw [comb,norm_pow,← pow_mul,mul_comm n 2,pow_mul,hgate]

theorem unit_peak (n : ℕ) (s : ℝ) : ‖comb n s s‖^2 = 1 := by
  rw [comb_readout]
  norm_num

theorem comb_period (n : ℕ) (s t : ℝ) :
    ‖comb n s (t + 2*Real.pi)‖^2 = ‖comb n s t‖^2 := by
  rw [comb_readout,comb_readout,add_sub_right_comm,Real.cos_add_two_pi]

theorem narrow_comb (s : ℝ) {d ε : ℝ} (hd : 0 < d) (hp : d ≤ Real.pi)
    (he : 0 < ε) : ∃ n : ℕ, FiniteSpectrum (comb n s) ∧ ‖comb n s s‖^2 = 1 ∧
      ∀ t : ℝ, d ≤ |t-s| → |t-s| ≤ Real.pi → ‖comb n s t‖^2 < ε := by
  have h₁ := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hp hd
  rw [Real.cos_zero] at h₁
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he
    (show (1+Real.cos d)/2 < 1 by linarith)
  refine ⟨n,comb_spectrum n s,unit_peak n s,fun t ht hπ => ?_⟩
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi hd.le hπ ht
  rw [Real.cos_abs] at hc
  rw [comb_readout]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (by linarith [Real.neg_one_le_cos (t-s)])
    (by linarith) n) hn

open scoped ComplexInnerProductSpace
abbrev Space (n : ℕ) := EuclideanSpace ℂ (Fin (n+1))

def coordinates (n : ℕ) : Space n ≃L[ℂ] (Fin (n+1) → ℂ) :=
  PiLp.continuousLinearEquiv 2 ℂ _

def run (n : ℕ) (t : ℝ) (x : Space n) : Space n :=
  (coordinates n).symm (fun i => mode i.val t * x i)

theorem run_add (n : ℕ) (s t : ℝ) (x : Space n) :
    run n (s+t) x = run n s (run n t x) := by
  ext i
  change mode i.val (s+t) * x i = mode i.val s * (mode i.val t * x i)
  rw [mode,mode,mode,Complex.ofReal_add,mul_add,Complex.exp_add,mul_assoc]

theorem run_zero (n : ℕ) (x : Space n) : run n 0 x = x := by
  ext i
  change mode i.val 0 * x i = x i
  simp [mode]

def flow (n : ℕ) (t : ℝ) : Space n ≃ₗᵢ[ℂ] Space n where
  toFun := run n t
  invFun := run n (-t)
  left_inv := fun x => by rw [← run_add,neg_add_cancel,run_zero]
  right_inv := fun x => by rw [← run_add,add_neg_cancel,run_zero]
  map_add' := by
    intro x y
    ext i
    exact mul_add (mode i.val t) (x i) (y i)
  map_smul' := by
    intro c x
    ext i
    exact mul_left_comm (mode i.val t) c (x i)
  norm_map' := by
    intro x
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq x]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change ‖mode i.val t * x i‖^2 = ‖x i‖^2
    have h : ‖mode i.val t‖ = 1 := by simp [mode,Complex.norm_exp]
    rw [norm_mul,h,one_mul]

theorem flow_strong (n : ℕ) (x : Space n) : Continuous (fun t => flow n t x) :=
  by
    have hc (k : ℝ) : Continuous (mode k) :=
      continuous_iff_continuousAt.mpr (fun u => (analytic_mode k u (mem_univ _)).continuousAt)
    exact (coordinates n).symm.continuous.comp
      (show Continuous (fun t : ℝ => fun i : Fin (n+1) => mode i.val t * x i) from
        continuous_pi fun i => (hc i.val).mul continuous_const)

theorem group (n : ℕ) (s t : ℝ) (x : Space n) :
    flow n (s+t) x = flow n s (flow n t x) := run_add n s t x

theorem period (n : ℕ) (x : Space n) : flow n (2*Real.pi) x = x := by
  ext i
  change mode i.val (2*Real.pi) * x i = x i
  have h : mode i.val (2*Real.pi) = (Complex.exp (2*Real.pi*Complex.I)^i.val)⁻¹ := by
    rw [mode,← Complex.exp_nat_mul,← Complex.exp_neg]
    push_cast
    ring_nf
  rw [h,Complex.exp_two_pi_mul_I,one_pow,inv_one,one_mul]

def ket (n : ℕ) : Space n :=
  (coordinates n).symm (fun i => (Real.sqrt ((n.choose i.val:ℝ) / 2^n) : ℂ))

theorem amplitude (n : ℕ) (s t : ℝ) :
    ⟪ket n,flow n t (flow n (-s) (ket n))⟫ = comb n s t := by
  rw [PiLp.inner_apply,comb_sum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  let a := Real.sqrt ((n.choose i.val:ℝ) / 2^n)
  rw [RCLike.inner_apply]
  change mode i.val t * (mode i.val (-s) * (a:ℂ)) * (starRingEnd ℂ) (a:ℂ) =
    mode i.val t * (mode i.val (-s) * ((n.choose i.val:ℂ) / 2^n))
  rw [Complex.conj_ofReal,mul_assoc,mul_assoc,← sq,← Complex.ofReal_pow]
  unfold a
  rw [Real.sq_sqrt (by positivity)]
  push_cast
  rfl

theorem ket_unit (n : ℕ) : ‖ket n‖ = 1 := by
  have h := amplitude n 0 0
  have hz : ∀ x, flow n 0 x = x := run_zero n
  rw [neg_zero,hz,hz,inner_self_eq_norm_sq_to_K] at h
  have hi : comb n 0 0 = 1 := by norm_num [comb,mode]
  rw [hi] at h
  have hr : ‖ket n‖ ^ 2 = (1:ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow,Complex.ofReal_one]
    exact h
  nlinarith [norm_nonneg (ket n)]

#print axioms group
#print axioms flow_strong
#print axioms period
#print axioms amplitude
#print axioms ket_unit

#print axioms analytic_agreement
#print axioms no_strict_pulse
#print axioms spectrum_analytic
#print axioms program_agreement
#print axioms no_finite_pulse
#print axioms comb_spectrum
#print axioms comb_readout
#print axioms comb_period
#print axioms narrow_comb
end Detector.TimeWindow
