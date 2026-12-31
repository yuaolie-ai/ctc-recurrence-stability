import PhaseSplit

/-! The real-energy lattice for the convention U(t) = exp(-itH).
The phase parameter θ is dimensionless, so the global phase is exp(-iθ). -/
noncomputable section
namespace Detector.Spectral

def wave (t E : ℝ) : ℂ := Complex.exp (-((t*E:ℝ):ℂ) * Complex.I)

def grid (T θ : ℝ) : Set ℂ := {z | ∃ n : ℤ, z = (((θ + 2*Real.pi*n)/T:ℝ):ℂ)}

theorem wave_phase (t E : ℝ) : wave t E = Detector.Return.phase t E := by
  rw [wave,Detector.Return.phase,neg_mul t E,Complex.ofReal_neg]

theorem wave_iff {T : ℝ} (hT : 0<T) (θ E : ℝ) :
    wave T E = wave 1 θ ↔ (E:ℂ) ∈ grid T θ := by
  rw [wave_phase,wave_phase,Detector.Return.phase,Detector.Return.phase,
    Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n,hn⟩
    have he := congrArg Complex.im hn
    simp only [Complex.mul_I_im,Complex.ofReal_re,Complex.add_im,← mul_assoc,
      Complex.mul_re,Complex.intCast_re,Complex.intCast_im,Complex.ofReal_im,
      Complex.re_ofNat,Complex.im_ofNat,zero_mul,mul_zero,sub_zero] at he
    refine ⟨-n,congrArg Complex.ofReal ?_⟩
    rw [eq_div_iff hT.ne',Int.cast_neg]
    linarith
  · rintro ⟨n,hn⟩
    have hh := (eq_div_iff hT.ne').mp (Complex.ofReal_injective hn)
    refine ⟨-n,?_⟩
    have he : -T*E = -1*θ + (-n:ℝ)*(2*Real.pi) := by linarith
    rw [he]
    push_cast
    ring

theorem wave_unit (t E : ℝ) : ‖wave t E‖ = 1 := by
  rw [wave,← Complex.ofReal_neg,Complex.norm_exp_ofReal_mul_I]

theorem wave_deriv (E t : ℝ) :
    HasDerivAt (fun r => wave r E) (wave t E * (-(E:ℂ) * Complex.I)) t := by
  have h := (((((hasDerivAt_id' t).mul_const E).ofReal_comp).neg).mul_const Complex.I).cexp
  simpa only [wave,one_mul] using h

#print axioms wave_phase
#print axioms wave_iff
#print axioms wave_unit
#print axioms wave_deriv
end Detector.Spectral
