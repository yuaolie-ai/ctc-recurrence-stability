import Detector

/-! From first-order energy splitting to distinct phases.  The argument
works on a two-sided punctured neighbourhood.  It applies injectivity of
the exponential to the difference of exponents, which need not hold for
the absolute energies. -/

open Filter Topology
noncomputable section
namespace Detector.Return

def phase (T E : ℝ) : ℂ := Complex.exp ((↑(-T*E) : ℂ) * Complex.I)

theorem eventually_phase_ne {T m : ℝ} (hT : 0 < T) (hm : 0 < m) {E₁ E₂ : ℝ → ℝ}
    (hs : Tendsto (fun c => (E₁ c - E₂ c)/c) (𝓝[≠] (0:ℝ)) (𝓝 m)) :
    ∀ᶠ c in 𝓝[≠] (0:ℝ), phase T (E₁ c) ≠ phase T (E₂ c) := by
  have hi : Tendsto (fun c : ℝ => c) (𝓝[≠] (0:ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hd : Tendsto (fun c => -(T : ℝ) * ((E₁ c - E₂ c)/c * c))
      (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := -T)).mul (hs.mul hi)
  have hc : ∀ᶠ c in 𝓝[≠] (0:ℝ), c ≠ 0 := eventually_mem_nhdsWithin
  filter_upwards [hc, hs.eventually_const_lt hm,
    hd.eventually_const_lt (neg_lt_zero.mpr Real.pi_pos),
    hd.eventually_lt_const Real.pi_pos] with c hc' hpos hmin hmax
  let X := ((↑(-T * E₁ c) : ℂ) * Complex.I) - ((↑(-T * E₂ c) : ℂ) * Complex.I)
  have him : X.im = -T * ((E₁ c - E₂ c)/c * c) := by
    rw [div_mul_cancel₀ _ hc']
    simp only [X, Complex.sub_im, Complex.mul_I_im, Complex.ofReal_re, mul_sub]
  intro he
  have he' : Complex.exp X = Complex.exp 0 :=
    (Complex.exp_eq_exp_iff_exp_sub_eq_one.mp he).trans Complex.exp_zero.symm
  have hz : X = 0 := Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (him.symm ▸ hmin) (him.symm ▸ hmax.le)
    (by rw [Complex.zero_im]; exact neg_lt_zero.mpr Real.pi_pos)
    (by rw [Complex.zero_im]; exact Real.pi_pos.le) he'
  apply mul_ne_zero (neg_ne_zero.mpr hT.ne') (mul_ne_zero hpos.ne' hc')
  rw [← him, hz, Complex.zero_im]

#print axioms eventually_phase_ne

end Detector.Return
