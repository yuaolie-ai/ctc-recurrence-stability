import SegalExpData

/-! The Weyl displacement is the strong limit of the cutoff exponentials.
The series holds on every particle-bounded vector for all real parameters. -/
open Filter Topology MeasureTheory
noncomputable section
namespace Detector.Boson.Weyl
open Detector.Boson Detector.Shell
open scoped ComplexInnerProductSpace
set_option maxHeartbeats 1200000

theorem weight_deriv (a t : ℝ) (n : ℕ) :
    HasDerivAt (fun s : ℝ => weight (s-a) (n+1)) (weight (t-a) n) t := by
  have h := ((((hasDerivAt_id' t).sub_const a).pow (n+1)).div_const
    ((n+1).factorial : ℝ)).ofReal_comp
  have hn : ((n:ℂ) + 1) ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero n)
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.add_sub_cancel,
    mul_one,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_add,Complex.ofReal_one] at h
  simp only [weight,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  convert h using 1
  rw [mul_div_mul_left _ _ hn]

theorem weight_integral (a t : ℝ) (n : ℕ) (v : F) :
    (∫ s in a..t, weight (s-a) n • v) = weight (t-a) (n+1) • v := by
  have hc : Continuous (fun s => weight (s-a) n • v) := by unfold weight; fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => (weight_deriv a s n).smul_const v) (hc.intervalIntegrable a t)
  simpa only [sub_self,weight,Complex.ofReal_zero,zero_pow (Nat.succ_ne_zero n),zero_div,
    zero_smul,sub_zero] using hi

theorem coeff_eq (k : Coeff Labels) {m : ℕ} {x : F} (hx : P m x = x)
    (a : ℝ) (n : ℕ) (t : ℝ) :
    (data k).coeff a n x t = weight (t-a) n • power k x n := by
  induction n generalizing t with
  | zero => simp [ParticleData.coeff,weight,power]
  | succ n ih =>
    rw [ParticleData.coeff]
    simp_rw [ih]
    change (∫ s in a..t, gen k (weight (s-a) n • power k x n)) = _
    simp_rw [gen_smul k (power_core k hx n)]
    exact weight_integral a t n (gen k (power k x n))

def displacement (k : Coeff Labels) (t : ℝ) : F ≃ₗᵢ[ℂ] F :=
  ((data k).dyson_all t).choose

theorem displacement_spec (k : Coeff Labels) (t : ℝ) :
    (data k).IsEvolution t (displacement k t) := ((data k).dyson_all t).choose_spec

theorem series (k : Coeff Labels) (t : ℝ) {m : ℕ} {x : F} (hx : P m x = x) :
    HasSum (fun n => weight t n • power k x n) (displacement k t x) := by
  refine ((displacement_spec k t).forward (m := m) (x := x) hx).congr_fun ?_
  intro n
  rw [coeff_eq k hx,sub_zero]

theorem absolute (k : Coeff Labels) (t : ℝ) {m : ℕ} {x : F} (hx : P m x = x) :
    Summable (fun n => ‖weight t n • power k x n‖) := by
  have h := (data k).absolute (m := m) (x := x) hx 0 t
  simpa only [coeff_eq k hx,sub_zero] using h

theorem inverse (k : Coeff Labels) (t : ℝ) :
    displacement k (-t) = (displacement k t).symm := by
  apply LinearIsometryEquiv.ext
  intro x
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (p_dense x)
  apply tendsto_nhds_unique (((displacement k (-t)).continuous.tendsto _).comp ht)
  apply (((displacement k t).symm.continuous.tendsto _).comp ht).congr
  intro n
  obtain ⟨m,hm⟩ := hu n
  apply ((displacement_spec k t).backward (m := m) (x := u n) hm).unique
  refine (series k (-t) hm).congr_fun ?_
  intro i
  rw [coeff_eq k hm,zero_sub]

#print axioms weight_deriv
#print axioms weight_integral
#print axioms coeff_eq
#print axioms displacement_spec
#print axioms series
#print axioms absolute
#print axioms inverse
end Detector.Boson.Weyl
