import ReadingPaths
import PauliFlow
import LatTolerance
open scoped ComplexInnerProductSpace ComplexConjugate
open Detector Detector.Return Detector.Trial Detector.Resonant Detector.Tolerance Detector.Spectral
open Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
namespace Detector.Reading
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {x y : H} {U : H ≃ₗᵢ[ℂ] H}


open Real Asymptotics

/-- 03. Coordinate form for a timelike integral curve. The metric and its
preservation along the given orbit are geometric input. -/
theorem proper_time {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c ξ : ℝ → V) (g : ℝ → V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (htan : ∀ t, HasDerivAt c (ξ t) t)
    (hpres : ∀ t, g t (ξ t) (ξ t) = g 0 (ξ 0) (ξ 0))
    (htime : g 0 (ξ 0) (ξ 0) < 0) (t h L : ℝ) (hL : 0 < L) :
    deriv c t = ξ t ∧
    (√(-g t (ξ t) (ξ t)) * h)^2 =
      -g t (h • deriv c t) (h • deriv c t) ∧
    -g t (h • deriv c t) (h • deriv c t) = -g t (ξ t) (ξ t)*h^2 ∧
    (∫ s in (0:ℝ)..L, √(-g s (ξ s) (ξ s))) = L * √(-g 0 (ξ 0) (ξ 0)) ∧
    0 < L * √(-g 0 (ξ 0) (ξ 0)) := by
  have h0 : 0 < -g 0 (ξ 0) (ξ 0) := neg_pos.mpr htime
  refine ⟨(htan t).deriv,?_,?_,?_,by positivity⟩
  · rw [(htan t).deriv,mul_pow,Real.sq_sqrt (by rw [hpres]; exact h0.le)]
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    ring
  · rw [(htan t).deriv]
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    ring
  · have hc : (fun s => √(-g s (ξ s) (ξ s))) = fun _ : ℝ => √(-g 0 (ξ 0) (ξ 0)) := by
      funext s
      rw [hpres s]
    rw [hc,intervalIntegral.integral_const,sub_zero,smul_eq_mul]

/-- 04. Real amplitudes embedded in ℂ. The sums give the two reduced density matrices
and the expectation of the simultaneous bit flip. -/
def bell (s : ℝ) (i j : Fin 2) : ℂ :=
  if i = j then ((Real.sqrt 2 : ℂ)⁻¹ * (if i=0 then 1 else (s:ℂ))) else 0

theorem bell_test (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (∀ i j, (∑ k, bell s i k * conj (bell s j k)) = if i=j then 1/2 else 0) ∧
    (∀ i j, (∑ k, bell s k i * conj (bell s k j)) = if i=j then 1/2 else 0) ∧
    (∑ i, ∑ j, conj (bell s i j) * bell s (1-i) (1-j)) = (s:ℂ) := by
  rcases hs with rfl|rfl <;> refine ⟨?_,?_,?_⟩
  all_goals try intro i j; fin_cases i <;> fin_cases j
  all_goals norm_num [bell,Fin.sum_univ_two,show (1:Fin 2) - 0 = 1 from rfl,
    Complex.conj_ofReal,half_factor,← neg_mul,← mul_neg]
  all_goals ring_nf
  all_goals rw [sq,half_factor] <;> norm_num

open Detector.Pauli Detector.Clifford
/-- 16. Mixed terms are displayed before using anticommutation. -/
theorem square_path (A B : H →L[ℂ] H) (h : Pair A B) (a b : ℝ) (x : H) :
    let r := √(a^2+b^2)
    let C := mixOp A B a b
    C (C x) = (a:ℂ)^2 • x + (b:ℂ)^2 • x +
      ((a:ℂ)*b) • (A (B x) + B (A x)) ∧ C (C x) = (r:ℂ)^2 • x := by
  intro r C
  refine ⟨?_,Clifford.square h (Real.sq_sqrt (by positivity)) x⟩
  simp only [C,mixOp,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    map_add,map_smul,h.left,h.right]
  module

/-- 17. Exact difference of the two concrete bounded Hamiltonians. -/
theorem hdiff (T u : ℝ) :
    ham T (cos u) (sin u) - ham T 1 u =
    (π/T) • ((cos u-1) • ZI + (sin u-u) • XX) := by
  simp only [ham,mixOp,Complex.coe_smul]
  module

theorem bend (T : ℝ) :
    (fun u : ℝ => ham T (cos u) (sin u) - ham T 1 u - ((-π/(2*T))*u^2) • ZI)
      =O[𝓝 0] (fun u => u^3) := by
  apply IsBigO.of_bound (|π/T| * (‖ZI‖+‖XX‖))
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) zero_lt_one] with u hu
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hu
  have hp : |u|^4 ≤ |u|^3 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) hu.le
  have h₁ : |cos u - (1-u^2/2)| ≤ |u|^3 := by
    linarith [Real.cos_bound hu.le, show 0 ≤ |u|^3 by positivity]
  have h₂ : |sin u - u| ≤ |u|^3 := by
    have hq := abs_le.mp (Real.sin_bound hu.le)
    have hd := abs_le.mp (show |u^3| ≤ |u|^3 by rw [abs_pow])
    rw [abs_le]
    constructor <;> linarith [hq.1,hq.2,hd.1,hd.2,show 0 ≤ |u|^3 by positivity]
  have hstep : ham T (cos u) (sin u) - ham T 1 u - ((-π/(2*T))*u^2) • ZI =
      (π/T) • ((cos u-(1-u^2/2)) • ZI + (sin u-u) • XX) := by
    rw [hdiff,show -π/(2*T)*u^2 = (π/T)*(-(u^2/2)) by ring]
    module
  have normR (t : ℝ) (Z : Two →L[ℂ] Two) : ‖t • Z‖ = |t| * ‖Z‖ := by
    have eq : t • Z = (t:ℂ) • Z := by ext1 x; simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
    rw [eq]
    exact (norm_smul (t:ℂ) Z).trans (by rw [Complex.norm_real,Real.norm_eq_abs])
  rw [hstep,normR,Real.norm_eq_abs,abs_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (norm_add_le _ _).trans
  rw [normR,normR]
  rw [add_mul,
    mul_comm ‖ZI‖,mul_comm ‖XX‖]
  exact add_le_add (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
    (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))

/-- 18. Sign s chooses one of the two spectral projections. -/
def piece (a b r s : ℝ) : Two :=
  (1/2:ℂ) • (input + (s:ℂ) • ((r:ℂ)⁻¹ • mixOp ZI XX a b input))

theorem probabilities {a b r : ℝ} (hr : r^2=a^2+b^2) (hp : 0<r)
    (s : ℝ) (hs : s=1 ∨ s= -1) :
    ‖piece a b r s‖^2 = 1/2 ∧
    ⟪input,piece a b r s⟫ = (1/2:ℂ) ∧
    ⟪input,piece a b r s⟫ = (1 + (s:ℂ) *
      ((a:ℂ)*⟪input,ZI input⟫ + (b:ℂ)*⟪input,XX input⟫)/r)/2 := by
  obtain ⟨v,hv,ho,he,_⟩ := Clifford.swap pauli_pair hr hp input_data.1 input_data.2.1 input_data.2.2
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  have heq : piece a b r s = (1/2:ℂ) • (input + (s:ℂ) • v) := by
    rw [piece,he, inv_smul_smul₀ hn]
  have hi : ⟪input,piece a b r s⟫ = (1/2:ℂ) := by
    rw [heq,inner_smul_right,inner_add_right,inner_smul_right,
      inner_self_eq_norm_sq_to_K,input_data.1,ho]
    simp
  refine ⟨?_,hi,by simp [hi,input_data.2.1,input_data.2.2]⟩
  rw [heq,norm_smul,mul_pow,norm_add_sq (𝕜 := ℂ),input_data.1,inner_smul_right,ho,norm_smul,hv]
  rcases hs with rfl|rfl <;> norm_num [norm_div]

/-- 19. The propagator is the autonomous one, evaluated on the fixed product input. -/
theorem returned {T a b r : ℝ} (ht : 0<T) (hr : r^2=a^2+b^2) (hp : 0<r) :
    ⟪input,flow T a b T input⟫ = (cos (π*r) : ℂ) ∧
    ph (-(π*r)) * (‖piece a b r 1‖^2 : ℝ) + ph (π*r) * (‖piece a b r (-1)‖^2 : ℝ)
      = (cos (π*r) : ℂ) := by
  constructor
  · rw [Pauli.endpoint (flow_graph T a b) ht (fun _ => rfl) hr hp,
        inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,input_data.1]
    simp only [mixOp,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      inner_smul_right,inner_add_right,input_data.2.1,input_data.2.2]
    simp
  · rw [(probabilities hr hp 1 (Or.inl rfl)).1,(probabilities hr hp (-1) (Or.inr rfl)).1]
    simp only [ph,Complex.exp_mul_I,Complex.ofReal_neg,Complex.ofReal_cos,
      Complex.cos_neg,Complex.sin_neg,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    ring

/-- 23. Inversion is restricted to the first monotone interval. -/
theorem first_window {r ε : ℝ} (h : 1 ≤ r) (k : r ≤ 3/2) (he : 0 ≤ ε) (hf : ε ≤ 1) :
    sin (π*(r-1)) ≤ ε ↔ r ≤ 1 + arcsin ε / π := by
  have hlo : 0 ≤ π*(r-1) := mul_nonneg pi_pos.le (by linarith)
  have hhi : π*(r-1) ≤ π/2 := by nlinarith [pi_pos]
  have hq := strictMonoOn_sin.le_iff_le (a := π*(r-1)) (b := arcsin ε)
    ⟨by linarith [pi_pos],hhi⟩ ⟨by linarith [pi_pos,arcsin_nonneg.mpr he],arcsin_le_pi_div_two _⟩
  rw [sin_arcsin (by linarith) hf] at hq
  rw [hq,← sub_le_iff_le_add',le_div_iff₀ pi_pos,mul_comm]

/-- 24. One-particle shell vectors may have angular degeneracy. -/
theorem two_shells (g₁ g₂ : H) (α ω : ℝ) (ho : 0<ω) (hg : ‖g₂‖=‖g₁‖) :
    ‖(α/ω) • g₁‖ = |α| * ‖g₁‖ / ω ∧
    ‖(α/(2*ω)) • g₂‖ = |α| * ‖g₁‖ / (2*ω) ∧
    ‖g₁‖^2/ω + ‖g₂‖^2/(2*ω) = 3*‖g₁‖^2/(2*ω) := by
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_div,hg,
    abs_of_pos ho,abs_of_pos (show 0<2*ω by positivity)]
  exact ⟨by ring,by ring,by ring⟩

/-- 25. Both occupation numbers cancel exactly. -/
theorem turns (n m : ℕ) (ω T S α : ℝ) (ht : T*ω=2*π) :
    wave T (n*ω + m*(2*ω) - α^2*S) =
      ph (-2*π*(n+2*m)) * ph (T*α^2*S) ∧
    ph (-2*π*(n+2*m)) * ph (T*α^2*S) = ph (T*α^2*S) := by
  constructor
  · unfold wave ph
    rw [← Complex.exp_add]
    congr 1
    have hh : -(T*(n*ω+m*(2*ω)-α^2*S)) = -2*π*(n+2*m)+T*α^2*S := by
      linear_combination -(n+2*(m:ℝ))*ht
    rw [← Complex.ofReal_neg,hh,Complex.ofReal_add,add_mul]
  · have hc : ph (-2*π*(n+2*m)) = 1 := by
      unfold ph
      convert Complex.exp_int_mul_two_pi_mul_I (-((n:ℤ)+2*m)) using 2
      push_cast
      ring
    rw [hc,one_mul]
end Detector.Reading

#print axioms Detector.Reading.proper_time
#print axioms Detector.Reading.bell_test
#print axioms Detector.Reading.square_path
#print axioms Detector.Reading.hdiff
#print axioms Detector.Reading.bend
#print axioms Detector.Reading.probabilities
#print axioms Detector.Reading.returned
#print axioms Detector.Reading.first_window
#print axioms Detector.Reading.two_shells
#print axioms Detector.Reading.turns
