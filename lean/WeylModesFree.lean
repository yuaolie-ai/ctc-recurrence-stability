import WeylModesField

/-! Commutation of the unbounded free field Hamiltonian with the
displacement generator. We first work at one oscillator, then sum
in each occupation coordinate using the established norm convergence. -/
open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
namespace Detector.Boson.Weyl

variable {T : ℝ} (hT : 0 < T) (g : Coeff Shell.Labels)
  {x y : F} {m : ℕ}

private def en (T : ℝ) (a : Occ Shell.Labels) : ℂ :=
  ((2 * Real.pi * (energy a:ℝ) / T:ℝ):ℂ)

private def freq (T : ℝ) (i : Shell.Labels) : ℂ :=
  ((2 * Real.pi * (i.1+1:ℝ) / T:ℝ):ℂ)

private theorem en_plus (a : Occ Shell.Labels) (i : Shell.Labels) :
    en T (a + Finsupp.single i 1) = en T a + freq T i := by
  simp only [en,freq,energy_plus,Nat.cast_add,Nat.cast_one,mul_add,add_div,Complex.ofReal_add]

private theorem en_minus (a : Occ Shell.Labels) (i : Shell.Labels) (hi : a i ≠ 0) :
    en T (a - Finsupp.single i 1) = en T a - freq T i := by
  rw [eq_sub_iff_add_eq,← en_plus,sub_single_add_back _ _ hi]

private theorem freq_k (i : Shell.Labels) :
    freq T i * k hT g i = Complex.I * g i := by
  have he : freq T i * (invFreq T i : ℂ) = 1 := by
    rw [freq,← Complex.ofReal_mul,invFreq]
    have h1 : 0 < 2*Real.pi*(i.1+1:ℝ) := by positivity
    rw [div_mul_div_cancel₀ hT.ne',div_self h1.ne',Complex.ofReal_one]
  rw [k_apply]
  calc
    _ = (freq T i * (invFreq T i:ℂ)) * (Complex.I * g i) := by ring
    _ = _ := by rw [he,one_mul]

private theorem freq_conj_k (i : Shell.Labels) :
    freq T i * conj (k hT g i) = -Complex.I * conj (g i) := by
  have h := congrArg (starRingEnd ℂ) (freq_k hT g i)
  simpa only [freq,map_mul,Complex.conj_ofReal,Complex.conj_I] using h

theorem term_comm (hxy : K T x y) (m : ℕ) (i : Shell.Labels) (a : Occ Shell.Labels) :
    term m i (k hT g i) y a + Complex.I * term m i (g i) x a =
      ((2*Real.pi*(energy a:ℝ)/T:ℝ):ℂ) * term m i (k hT g i) x a := by
  have hdiag (b : Occ Shell.Labels) : y b = en T b * x b := hxy b
  have hl : lower m i y a = (en T a + freq T i) * lower m i x a := by
    rw [lower_apply,lower_apply]
    split
    · rw [hdiag,en_plus]
      ring
    · ring
  have hr : ContinuousLinearMap.adjoint (lower m i) y a =
      (en T a - freq T i) * ContinuousLinearMap.adjoint (lower m i) x a := by
    rw [adjoint_lower_apply,adjoint_lower_apply]
    split
    · ring
    · next h =>
      rw [hdiag,en_minus _ _ (not_or.mp h).1]
      ring
  change _ = en T a * _
  simp only [term,lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hl,hr]
  linear_combination (lower m i x a) * (freq_conj_k hT g i) -
    (ContinuousLinearMap.adjoint (lower m i) x a) * (freq_k hT g i)

theorem free_comm (hx : P m x = x) (hxy : K T x y) :
    K T (segal (k hT g) x) (segal (k hT g) y + Complex.I • segal g x) := by
  have hy := hxy.preserve hx
  rw [segal_core _ hx,segal_core _ hy,segal_core _ hx]
  intro a
  have hs (v : Coeff Shell.Labels) (z : F) :
      HasSum (fun i => term (m+1) i (v i) z a) (segalCut (m+1) v z a) := by
    have h := (innerSL ℂ (ket a)).hasSum (segal_sum (m+1) v z)
    change HasSum (fun i => ⟪ket a,term (m+1) i (v i) z⟫) ⟪ket a,segalCut (m+1) v z⟫ at h
    simpa only [ket_inner] using h
  simp only [lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  apply ((hs (k hT g) y).add ((hs g x).mul_left Complex.I)).unique
  apply ((hs (k hT g) x).mul_left (en T a)).congr_fun
  exact fun i => term_comm hT g hxy (m+1) i a

#print axioms term_comm
#print axioms free_comm
end Detector.Boson.Weyl
