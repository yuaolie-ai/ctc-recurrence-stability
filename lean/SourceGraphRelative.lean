import SourceGraphField

/-! Arbitrarily small relative bound for the field on the free graph.
The constants hold at every finite or infinite angular multiplicity. -/
open Filter Topology
noncomputable section
set_option maxHeartbeats 1600000
namespace Detector.Boson.Weyl
variable {T : ℝ} {x y w : F}

theorem segment_tail (hT : 0 < T) (g : Coeff Shell.Labels) (h : K T x y)
    (hw : Tendsto (fun n => segal g (P n x)) atTop (𝓝 w)) (n : ℕ) :
    dist (segal g (P (4^n) x)) w ≤
      12*‖g‖*(T/(2*Real.pi))*(1/2:ℝ)^n*‖y‖ := by
  let f := fun i : ℕ => segal g (P (4^i) x)
  let C := 6*‖g‖*(T/(2*Real.pi))*‖y‖
  have hC : 0 ≤ C := by unfold C; positivity
  have hi (m : ℕ) (hm : n ≤ m) :
      dist (f n) (f m) + 2*C*(1/2:ℝ)^m ≤ 2*C*(1/2:ℝ)^n := by
    induction m,hm using Nat.le_induction with
    | base => rw [dist_self,zero_add]
    | succ m _ ih =>
      have hh : dist (f m) (f (m+1)) ≤ C*(1/2:ℝ)^m :=
        segment hT g h (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)) le_rfl
      rw [pow_succ]
      linarith only [dist_triangle (f n) (f m) (f (m+1)),hh,ih]
  have hpow : Tendsto (fun m : ℕ => (4:ℕ)^m) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro i
    exact (Nat.lt_two_pow_self (n := i)).le.trans (Nat.pow_le_pow_left (by norm_num) _)
  have ht : Tendsto f atTop (𝓝 w) := hw.comp hpow
  apply le_of_tendsto (tendsto_const_nhds.dist ht)
  filter_upwards [eventually_ge_atTop n] with m hm
  refine (le_add_of_nonneg_right (show 0 ≤ 2*C*(1/2:ℝ)^m by positivity)).trans ?_
  exact (hi m hm).trans_eq (by unfold C; ring)

theorem relative_zero (hT : 0 < T) (g : Coeff Shell.Labels) (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y w : F, K T x y →
      Tendsto (fun n => segal g (P n x)) atTop (𝓝 w) →
      ‖w‖ ≤ ε*‖y‖ + B*‖x‖ := by
  have hz : Tendsto (fun n : ℕ => 12*‖g‖*(T/(2*Real.pi))*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := 12*‖g‖*(T/(2*Real.pi)))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  obtain ⟨n,hn⟩ := (hz.eventually_lt_const he).exists
  let M := (4:ℕ)^n
  refine ⟨2*‖g‖*Real.sqrt ((M:ℝ)+1),by positivity,fun x y w h hw => ?_⟩
  have hp : P M (P M x) = P M x := by rw [p_nested,min_self]
  have hl : ‖w - segal g (P M x)‖ ≤ ε * ‖y‖ := by
    rw [← dist_eq_norm,dist_comm]
    exact (segment_tail hT g h hw n).trans (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _))
  have hu := gen_bound g hp
  rw [gen,norm_smul,norm_neg,Complex.norm_I,one_mul] at hu
  have hh := hu.trans (mul_le_mul_of_nonneg_left (p_contract M x) (by positivity))
  simpa only [sub_add_cancel] using
    (norm_add_le (w - segal g (P M x)) (segal g (P M x))).trans (add_le_add hl hh)

#print axioms segment_tail
#print axioms relative_zero
end Detector.Boson.Weyl
