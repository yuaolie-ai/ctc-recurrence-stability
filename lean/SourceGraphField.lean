import SourceGraphTail

/-! The unbounded field admits an extension on the full free graph.
The approximation uses the actual Fock number projections. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
namespace Detector.Boson.Weyl
variable {T : ℝ} {x y : F}

theorem segment (hT : 0 < T) (g : Coeff Shell.Labels) (h : K T x y)
    {n M : ℕ} (hl : 4^n ≤ M) (hu : M ≤ 4^(n+1)) :
    dist (segal g (P (4^n) x)) (segal g (P M x)) ≤
      6*‖g‖*(T/(2*Real.pi))*‖y‖*(1/2:ℝ)^n := by
  have h₁ : (4:ℝ)^n = (2^n:ℝ)^2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h₂ : Real.sqrt ((M:ℝ)+1) ≤ 3*(2:ℝ)^n := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have ht : (M:ℝ) ≤ (4:ℝ)^(n+1) := by exact_mod_cast hu
    have hg : (1:ℝ) ≤ 4^n := one_le_pow₀ (by norm_num)
    rw [pow_succ] at ht
    rw [mul_pow,← h₁]
    linarith
  have h₃ : T/(2*Real.pi) / (((4^n:ℕ):ℝ)+1) ≤ T/(2*Real.pi) / (2^n:ℝ)^2 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [← h₁]
    push_cast
    linarith
  refine (step_tail hT h g hl).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2*‖g‖))
    (mul_le_mul_of_nonneg_right h₃ (norm_nonneg y)) (by positivity) (by positivity)).trans_eq ?_
  rw [div_pow,one_pow]
  field_simp
  ring

theorem field_exists {T : ℝ} (hT : 0 < T) (g : Coeff Shell.Labels) (x y : F) (h : K T x y) :
    ∃ w, Tendsto (fun n => segal g (P n x)) atTop (𝓝 w) := by
  let u := fun n : ℕ => segal g (P (4^n) x)
  let C := 6*‖g‖*(T/(2*Real.pi))*‖y‖
  have hC : CauchySeq u := by
    apply cauchySeq_of_le_geometric (1/2) C (by norm_num)
    intro n
    exact segment hT g h (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)) le_rfl
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨w,Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  have hε' := half_pos hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hw (ε/2) hε'
  have hz : Tendsto (fun n : ℕ => C*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hz.eventually_lt_const hε')
  refine ⟨4^(max N k),?_⟩
  intro m hm
  let n := Nat.log 4 m
  have hp : 0 < 4^(max N k) := by positivity
  have hl : 4^n ≤ m := Nat.pow_log_le_self 4 (by omega : m ≠ 0)
  have hu : m ≤ 4^(n+1) := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 4) m).le
  have hnk : max N k ≤ n := Nat.le_log_of_pow_le (by norm_num) hm
  refine (dist_triangle_left _ _ (u n)).trans_lt ?_
  have he := (segment hT g h hl hu).trans_lt (hk n (le_trans (le_max_right _ _) hnk))
  exact (add_lt_add he (hN n (le_trans (le_max_left _ _) hnk))).trans_eq (add_halves ε)

#print axioms segment
#print axioms field_exists
end Detector.Boson.Weyl
