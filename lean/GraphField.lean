import TwoLimits

/-! Extension of the bare interaction after a graph regularizer.

A particle cutoff M gives only O(√M) growth. If a bounded operator J has
O(1/M) tails in particle number, the products of the cutoffs with J converge
in operator norm. We first compare cutoffs between 4^n+1 and 4^(n+1)+1,
then pass from this geometric subsequence to all integers.
-/
open Filter Topology
noncomputable section
namespace Detector.Boson.Graph

section Abstract
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {B : ℝ} (D : ParticleData H B)

private theorem cut_growth (M : ℕ) (x : H) :
    ‖D.C M 0 x‖ ≤ B * Real.sqrt ((M : ℝ)+1) * ‖x‖ := by
  rw [D.compress]
  exact (D.contract M _).trans ((D.growth M 0 _ (by rw [D.nested, min_self])).trans
    (mul_le_mul_of_nonneg_left (D.contract M x) (mul_nonneg D.nonneg (Real.sqrt_nonneg _))))

private theorem cut_stable {k M : ℕ} (hm : k+1 ≤ M) (x : H) :
    D.C M 0 (D.P k x) = D.G 0 (D.P k x) := by
  have he : D.P k (D.P k x) = D.P k x := by rw [D.nested, min_self]
  rw [D.compress, D.proj_mono (by omega : k ≤ M) he, D.proj_mono hm (D.raise k 0 _ he)]

variable (J : H →L[ℂ] H) {C : ℝ}

private theorem cut_diff (hc : 0 ≤ C)
    (h : ∀ m : ℕ, ∀ x : H, ‖J x - D.P m (J x)‖ ≤ C / ((m:ℝ)+1) * ‖x‖)
    {n M : ℕ} (hl : 4^n+1 ≤ M) (hu : M ≤ 4^(n+1)+1) :
    dist ((D.C (4^n+1) 0).comp J) ((D.C M 0).comp J) ≤
      (6*B*C)*(1/2:ℝ)^n := by
  have hB := D.nonneg
  have h₁ : (4:ℝ)^n = (2^n:ℝ)^2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h₂ : Real.sqrt ((M:ℝ)+1) ≤ 3*(2:ℝ)^n := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have ht : (M:ℝ) ≤ (4:ℝ)^(n+1)+1 := by exact_mod_cast hu
    have hg : (1:ℝ) ≤ 4^n := one_le_pow₀ (by norm_num)
    rw [pow_succ] at ht
    rw [mul_pow, ← h₁]
    linarith
  have h₃ : C / (((4^n:ℕ):ℝ)+1) ≤ C / (2^n:ℝ)^2 := by
    apply div_le_div_of_nonneg_left hc (by positivity)
    rw [← h₁]
    push_cast
    linarith
  rw [dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let t := J x - D.P (4^n) (J x)
  have ht : ‖t‖ ≤ C / (2^n:ℝ)^2 * ‖x‖ :=
    (h _ x).trans (mul_le_mul_of_nonneg_right h₃ (norm_nonneg _))
  have hb (k : ℕ) (hk : k ≤ M) :
      ‖D.C k 0 t‖ ≤ B * (3*(2:ℝ)^n) * (C / (2^n:ℝ)^2 * ‖x‖) := by
    apply (cut_growth D k t).trans
    have hr : Real.sqrt ((k:ℝ)+1) ≤ Real.sqrt ((M:ℝ)+1) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hk 1)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hr.trans h₂) hB)
      ht (norm_nonneg _) (by positivity)
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  have he :
      D.C (4^n+1) 0 (J x) - D.C M 0 (J x) = D.C (4^n+1) 0 t - D.C M 0 t := by
    dsimp only [t]
    rw [map_sub, map_sub, cut_stable D le_rfl, cut_stable D hl, sub_sub_sub_cancel_right]
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add (hb _ hl) (hb _ le_rfl)).trans ?_)
  rw [div_pow, one_pow]
  apply le_of_eq
  field_simp
  ring

theorem norm_cut_limit [CompleteSpace H] (hc : 0 ≤ C)
    (h : ∀ m : ℕ, ∀ x : H, ‖J x - D.P m (J x)‖ ≤ C / ((m:ℝ)+1) * ‖x‖) :
    ∃ V : H →L[ℂ] H, Tendsto (fun m => (D.C m 0).comp J) atTop (𝓝 V) := by
  let f := fun m => (D.C m 0).comp J
  let u := fun n : ℕ => f (4^n+1)
  have hC : CauchySeq u := by
    apply cauchySeq_of_le_geometric (1/2) (6*B*C) (by norm_num)
    intro n
    exact cut_diff D J hc h (Nat.add_le_add_right (Nat.pow_le_pow_right
      (by norm_num) (Nat.le_succ n)) 1) le_rfl
  obtain ⟨V,hV⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨V,Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  have hε' := half_pos hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hV (ε/2) hε'
  have hz : Tendsto (fun n : ℕ => (6*B*C)*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := 6*B*C)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hz.eventually_lt_const hε')
  refine ⟨4^(max N K)+1,?_⟩
  intro m hm
  let n := Nat.log 4 (m-1)
  have hp : 0 < 4^(max N K) := by positivity
  have hl : 4^n+1 ≤ m := by
    have hh := Nat.pow_log_le_self 4 (by omega : m-1 ≠ 0)
    change 4 ^ Nat.log 4 (m-1)+1 ≤ m
    omega
  have hu : m ≤ 4^(n+1)+1 := by
    have hh := Nat.lt_pow_succ_log_self (by norm_num : 1 < 4) (m-1)
    change m ≤ 4^(Nat.log 4 (m-1)).succ+1
    omega
  have hnk : max N K ≤ n := Nat.le_log_of_pow_le (by norm_num) (by omega)
  refine (dist_triangle_left _ _ (u n)).trans_lt ?_
  have he := (cut_diff D J hc h hl hu).trans_lt (hK n (le_trans (le_max_right _ _) hnk))
  exact (add_lt_add he (hN n (le_trans (le_max_left _ _) hnk))).trans_eq (add_halves ε)

end Abstract

/-- Bare transverse interaction at rest, with particle-number cutoff. -/
def Vcut (d : Profile) (q m : ℕ) : Joint F →L[ℂ] Joint F :=
  Complex.I • d.field.trunc 1 q m 0

private theorem composed_scale {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : H →L[ℂ] H) (L : ℕ → H →L[ℂ] H) (V : H →L[ℂ] H)
    (h : Tendsto (fun m => (L m).comp J) atTop (𝓝 V)) :
    Tendsto (fun m => (Complex.I • L m).comp J) atTop (𝓝 (Complex.I • V)) := by
  have hh (m : ℕ) : (Complex.I • L m).comp J = Complex.I • (L m).comp J := by
    ext
    rfl
  simp only [hh]
  exact (tendsto_const_nhds (x := Complex.I)).smul h

set_option maxHeartbeats 550000 in
theorem graph_field_norm (d : Profile) (q : ℕ) (J : Joint F →L[ℂ] Joint F)
    (h : ∃ C:ℝ, 0≤C ∧ ∀ m:ℕ, ∀ x:Joint F,
      ‖J x - d.field.P₂ m (J x)‖ ≤ C / ((m:ℝ)+1) * ‖x‖) :
    ∃ V : Joint F →L[ℂ] Joint F, Tendsto (fun m => (Vcut d q m).comp J) atTop (𝓝 V) := by
  obtain ⟨C,hc,ht⟩ := h
  obtain ⟨V,hV⟩ := norm_cut_limit (d.field.particle 1 q) J hc ht
  refine ⟨Complex.I • V,?_⟩
  exact composed_scale J (fun m => d.field.trunc 1 q m 0) V hV

theorem graph_field (d : Profile) (q : ℕ) (J : Joint F →L[ℂ] Joint F)
    (h : ∃ C:ℝ, 0≤C ∧ ∀ m:ℕ, ∀ x:Joint F,
      ‖J x - d.field.P₂ m (J x)‖ ≤ C / ((m:ℝ)+1) * ‖x‖) :
    ∃ V : Joint F →L[ℂ] Joint F, ∀ x, Tendsto (fun m => Vcut d q m (J x)) atTop (𝓝 (V x)) := by
  obtain ⟨V,hV⟩ := graph_field_norm d q J h
  refine ⟨V,fun x => ?_⟩
  exact (ContinuousLinearMap.apply ℂ (Joint F) x).continuous.continuousAt.tendsto.comp hV

#print axioms norm_cut_limit
#print axioms graph_field_norm
#print axioms graph_field

end Detector.Boson.Graph
end
