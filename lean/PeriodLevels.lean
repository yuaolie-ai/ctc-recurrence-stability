import PeriodGroups

/-! The actual two-level group used in Fig. 1 and its generator. The time
variable ranges over the whole real line, including negative windings. -/
open Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Periods
open Detector.Orbit Detector.Orbit.Seam Detector.Generator

open Detector.FieldCuts Detector.Autonomy Detector.Spectral Detector.Reading
open Detector.Resonant Real

theorem wave_turns (t E : ℝ) : wave t E = 1 ↔ Multiple (2*π) (t*E) := by
  have h := relative_grid 1 0 (t*E) zero_lt_one
  have e : wave 1 0 = 1 := by simp [wave]
  have b : wave 1 (t*E) = wave t E := by simp [wave]
  rw [e,div_one,b,sub_zero,mul_one] at h
  simpa only [Multiple,mul_comm (2*π)] using h

theorem wave_product (t s E : ℝ) : wave (t+s) E = wave t E * wave s E := by
  simp only [wave,add_mul,Complex.ofReal_add,neg_add,Complex.exp_add]

namespace Levels
abbrev Q := Joint ℂ
def U (E t : ℝ) : Q ≃ₗᵢ[ℂ] Q := interferometer 0 (-(t*E))
def H (E : ℝ) (v : Q) : Q := pair 0 ((E:ℂ)*v true)
def low : Q := pair 1 0
def high : Q := pair 0 1
def input : Q := plus low high
def darkPort : Q := plus low (-high)
def signal (E t : ℝ) := ‖⟪darkPort,U E t input⟫‖^2

theorem apply_U (E t : ℝ) (v : Q) :
    U E t v = pair (v false) (wave t E * v true) := by
  change pair (wave 1 (-0) * v false) (wave 1 (- -(t*E)) * v true) = _
  simp [wave]

theorem derivative (E : ℝ) (v : Q) :
    HasDerivAt (fun t => U E t v) ((-Complex.I) • H E v) 0 := by
  have hd := (hasDerivAt_const (0:ℝ) (v false)).prodMk
    ((wave_deriv E 0).mul_const (v true))
  have hj := ((FieldCuts.join (F := ℂ)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (f :=
    fun t : ℝ => (v false,wave t E*v true)) 0 hd
  have hv : (-Complex.I) • H E v =
      FieldCuts.join (0,wave 0 E * (-(E:ℂ)*Complex.I)*v true) := by
    rw [H,pair_scale]
    change pair _ _ = pair _ _
    apply pair_equal.mpr
    simp [wave]; ring
  rw [hv]
  simp only [apply_U]
  exact hj

theorem dynamics (E : ℝ) : Autonomous (fun x y => y = H E x) (U E) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro v; rw [apply_U]; simp [wave,pair_split]
  · intro t s v; simp only [apply_U,fst,snd,wave_product,mul_assoc]
  · intro v
    have h : Continuous (fun t => wave t E) :=
      continuous_iff_continuousAt.mpr (fun t => (wave_deriv E t).continuousAt)
    simp only [apply_U]
    exact FieldCuts.join.continuous.comp (continuous_const.prodMk (h.mul continuous_const))
  · intro v y
    constructor
    · rintro rfl; exact derivative E v
    · intro hy
      exact (smul_right_inj (neg_ne_zero.mpr Complex.I_ne_zero)).mp (hy.unique (derivative E v))

theorem diagonal (E : ℝ) :
    H E low = 0 ∧ H E high = (E:ℂ) • high ∧ ‖low‖ = 1 ∧ ‖high‖ = 1 ∧ ⟪low,high⟫ = 0 := by
  refine ⟨?_,?_,pair_data (1:ℂ) norm_one⟩
  · simp only [low,H,snd,mul_zero]
    exact (pair_split (0:Q))
  · rw [H,high,pair_scale,snd,smul_zero,smul_eq_mul]

theorem ports :
    ‖input‖ = 1 ∧ ‖darkPort‖ = 1 ∧ ⟪darkPort,input⟫ = 0 := by
  obtain ⟨_,_,ha,hb,ho⟩ := diagonal 0
  have h := arms (U := U 0 0) (a := 0) (b := 0) ha hb ho
    (by rw [(dynamics 0).zero];simp [ph]) (by rw [(dynamics 0).zero];simp [ph])
  exact ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩

theorem scalar_iff (E t : ℝ) : Scalar (U E t) ↔ wave t E = 1 := by
  constructor
  · rintro ⟨z,hz⟩
    have hh := hz (pair 1 1)
    rw [apply_U,pair_scale,fst,snd,smul_eq_mul,mul_one,mul_one] at hh
    exact (pair_equal.mp hh).2.trans (pair_equal.mp hh).1.symm
  · intro h
    exact ⟨1,fun v => by rw [apply_U,h,one_mul,pair_split,one_smul]⟩

theorem transmission (E t : ℝ) : signal E t = Real.sin (t*E/2)^2 := by
  simpa only [zero_sub,neg_neg] using (two_knobs 0 (-(t*E))).2.2

theorem exact_grid (E t : ℝ) (hp : 0 < E) :
    Scalar (U E t) ↔ Multiple (2*π/E) t := by
  rw [scalar_iff,wave_turns]
  unfold Multiple
  apply exists_congr
  intro n
  rw [← mul_div_assoc,eq_div_iff hp.ne']

theorem least (E : ℝ) (hp : 0 < E) :
    IsLeast {t | 0<t ∧ Scalar (U E t)} (2*π/E) :=
  least_multiple (by positivity) (fun t => exact_grid E t hp)

theorem illustration (t : ℝ) : Scalar (U (2/3) t) ↔ Multiple (3*π) t := by
  rw [exact_grid _ _ (by norm_num),show 2*π/(2/3) = 3*π by ring]

theorem reading_pi : signal (2/3) π = 3/4 := by
  rw [transmission,show π*(2/3)/2 = π/3 by ring,Real.sin_pi_div_three,div_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

theorem mismatch : ¬∃ z : ℂ, U (2/3) π input = z • input := by
  rintro ⟨z,hz⟩
  have he := reading_pi
  rw [signal,hz,inner_smul_right,ports.2.2] at he
  norm_num at he

theorem half_swap : U 1 π input = darkPort := by
  have h : wave π 1 = -1 := by
    rw [wave,mul_one,neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I]
    norm_num
  have ha : U 1 π low = low := by simp [apply_U,low]
  have hb : U 1 π high = -high := by
    rw [apply_U,h,high,← neg_one_smul ℂ (pair (0:ℂ) 1),pair_scale]
    simp
  simp only [input,darkPort,plus,map_smul,map_add,ha,hb]
end Levels
end Detector.Periods

#print axioms Detector.Periods.wave_turns
#print axioms Detector.Periods.wave_product
#print axioms Detector.Periods.Levels.apply_U
#print axioms Detector.Periods.Levels.derivative
#print axioms Detector.Periods.Levels.dynamics
#print axioms Detector.Periods.Levels.diagonal
#print axioms Detector.Periods.Levels.ports
#print axioms Detector.Periods.Levels.scalar_iff
#print axioms Detector.Periods.Levels.transmission
#print axioms Detector.Periods.Levels.exact_grid
#print axioms Detector.Periods.Levels.least
#print axioms Detector.Periods.Levels.illustration
#print axioms Detector.Periods.Levels.reading_pi
#print axioms Detector.Periods.Levels.mismatch
#print axioms Detector.Periods.Levels.half_swap
