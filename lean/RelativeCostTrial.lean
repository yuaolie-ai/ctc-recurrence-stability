import RelativeCostProjection

/-! Exact trial-state trace distance. The positive spectral root is
realized by an explicit vector. A sharp quadratic estimate proves that
the negative spectrum and all directions in the complement cannot
increase the absolute variational maximum. The endpoint cases t=0,1
need no choice of a normalized component in a zero subspace. -/
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Marginal
open Detector.Return Detector.Trial Detector.Resonant
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {a b ψ : H} {p : ℝ}
set_option maxHeartbeats 1400000

def root (t : ℝ) := (1 + Real.sqrt (1+8*t)) / 4

private theorem root_laws {t : ℝ} (ht : 0 ≤ t) :
    1/2 ≤ root t ∧ (root t)^2 - root t/2 = t/2 ∧ root t ≤ 1/2+t := by
  have h := Real.sq_sqrt (show 0 ≤ 1+8*t by linarith)
  have hp := Real.sqrt_nonneg (1+8*t)
  unfold root
  refine ⟨?_,?_,?_⟩
  · nlinarith
  · linarith
  · nlinarith [sq_nonneg (Real.sqrt (1+8*t) - 1)]

private theorem sharp_weighted {r d s t l μ : ℝ}
    (h1 : r^2 + d^2 = 1) (h2 : s^2 + t^2 ≤ 1)
    (hl : 0 ≤ l) (hl' : l ≤ r*s + d*t)
    (hμ : 1/2 ≤ μ) (he : μ^2 - μ/2 = d^2/2) :
    |l^2 - 1/2 * s^2| ≤ μ := by
  have hp : 0 < μ := by linarith
  have hz : 0 < (μ+1/2)*μ := by positivity
  have hA : r^2*μ + d^2*(μ+1/2) = (μ+1/2)*μ := by
    linarith [congrArg (fun u => u*μ) h1]
  have hcs : (r*s+d*t)^2 ≤ s^2*(μ+1/2)+t^2*μ := by
    apply le_of_mul_le_mul_right _ hz
    have hi : (r*s+d*t)^2*((μ+1/2)*μ) + (r*t*μ-d*s*(μ+1/2))^2 =
        (s^2*(μ+1/2)+t^2*μ)*(r^2*μ + d^2*(μ+1/2)) := by ring
    rw [hA] at hi
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq hi
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith [sq_nonneg l,sq_nonneg t]
  · linarith [pow_le_pow_left₀ hl hl' 2,mul_le_mul_of_nonneg_right h2 hp.le]

def escape (a b ψ : H) := ‖ψ - projection a b ψ‖^2

theorem sharp_upper (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ho : ⟪a,b⟫ = 0)
    (hψ : ‖ψ‖ = 1) : distance ψ (mixture a b) ≤ root (escape a b ψ) := by
  apply Detector.Return.distance_le
  intro v hv
  let Q := projection a b
  have hsplit : ⟪ψ,v⟫ = ⟪Q ψ,Q v⟫ + ⟪ψ - Q ψ,v - Q v⟫ := by
    rw [inner_sub_left,projection_orthogonal ha hb ho,sub_zero,projection_symm,
      projection_idem ha hb ho,inner_sub_right,add_sub_cancel]
  have hnorm : ‖⟪ψ,v⟫‖ ≤ ‖Q ψ‖*‖Q v‖ + ‖ψ-Q ψ‖*‖v-Q v‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
  rw [mixture_probability ha hb ho]
  have hr := root_laws (show 0 ≤ escape a b ψ from sq_nonneg _)
  apply sharp_weighted _ _ (norm_nonneg _) hnorm hr.1 hr.2.1
  · rw [pythagoras ha hb ho,hψ,one_pow]
  · rw [pythagoras ha hb ho]
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg v) hv 2

/-- Explicit positive eigenvector in the span of ψ and Qψ. -/
theorem trial_vector (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ho : ⟪a,b⟫ = 0)
    (hψ : ‖ψ‖ = 1) :
    let μ := root (escape a b ψ)
    let v := (μ:ℂ) • ψ + (1/2:ℂ) • (ψ - projection a b ψ)
    v ≠ 0 ∧ (rankOne ψ - mixture a b) v = (μ:ℂ) • v := by
  let t := escape a b ψ
  let μ := root t
  let v := (μ:ℂ) • ψ + (1/2:ℂ) • (ψ - projection a b ψ)
  obtain ⟨hl,he,_⟩ := root_laws (show 0 ≤ t from sq_nonneg _)
  have hp : 0 < μ := by exact lt_of_lt_of_le (by norm_num) hl
  have ht : ⟪ψ,ψ - projection a b ψ⟫ = (t:ℂ) := by
    have hs := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (ψ - projection a b ψ)
    rw [inner_sub_left,projection_orthogonal ha hb ho,sub_zero] at hs
    exact hs.trans (by simp [t,escape])
  have hu : ⟪ψ,v⟫ = (μ:ℂ)*((μ:ℂ)+1/2) := by
    have hc : μ + 1/2*t = μ*(μ+1/2) := by dsimp [μ]; linarith
    dsimp only [v]
    rw [inner_add_right,inner_smul_right,inner_smul_right,ht,
      inner_self_eq_norm_sq_to_K,hψ,RCLike.ofReal_one,one_pow,mul_one]
    simpa using congrArg Complex.ofReal hc
  change v ≠ 0 ∧ (rankOne ψ - mixture a b) v = (μ:ℂ) • v
  constructor
  · intro h
    rw [h,inner_zero_right] at hu
    have hz : μ*(μ+1/2) ≠ 0 := by positivity
    exact (Complex.ofReal_ne_zero.mpr hz) (by simpa using hu.symm)
  · change ⟪ψ,v⟫ • ψ - mixture a b v = (μ:ℂ) • v
    rw [hu,mixture_apply]
    dsimp only [v]
    rw [map_add,map_smul,map_smul,map_sub,projection_idem ha hb ho,sub_self,smul_zero,
      add_zero,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    module

theorem sharp_trial_distance (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ho : ⟪a,b⟫ = 0)
    (hψ : ‖ψ‖ = 1) : distance ψ (mixture a b) = root (escape a b ψ) := by
  refine le_antisymm (sharp_upper ha hb ho hψ) ?_
  let μ := root (escape a b ψ)
  let v := (μ:ℂ) • ψ + (1/2:ℂ) • (ψ - projection a b ψ)
  have hn : 0 ≤ μ := le_trans (by norm_num) (root_laws (show 0 ≤ escape a b ψ from sq_nonneg _)).1
  obtain ⟨hv,he⟩ := trial_vector ha hb ho hψ
  have h := (rankOne ψ - mixture a b).le_opNorm v
  rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn] at h
  exact (le_of_mul_le_mul_right h (norm_pos_iff.mpr hv)).trans
    (pure_op_le_distance hψ (normal_trial ha hb))

theorem sharp_trial [CompleteSpace H]
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ho : ⟪a,b⟫ = 0)
    (hψ : ‖ψ‖ = 1) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    let t := ‖ψ - projection a b ψ‖^2
    singularNorm (rankOne ψ - mix p (rankOne ψ) (mixture a b))/2 =
      p * ((1 + Real.sqrt (1+8*t))/4) ∧
    (1 + Real.sqrt (1+8*t))/4 ≤ 1/2+t ∧
    t ≤ ‖a+b - (Real.sqrt 2:ℂ) • ψ‖^2/2 := by
  let σ := mix p (rankOne ψ) (mixture a b)
  have hd : distance ψ σ = p * distance ψ (mixture a b) := by
    apply le_antisymm
    · apply Detector.Return.distance_le
      intro v hv
      dsimp only [σ]
      rw [mix_re,pure_test,show ∀ x y : ℝ, x - ((1-p)*x + p*y) = p*(x-y) by intros; ring,
        abs_mul,abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (test_le ψ (mixture a b) v hv) hp
    · rcases hp.eq_or_lt with h|h
      · rw [← h,zero_mul]
        exact (abs_nonneg _).trans (test_le ψ σ 0 (by simp))
      rw [mul_comm,← le_div_iff₀ h]
      apply Detector.Return.distance_le
      intro v hv
      have he := test_le ψ σ v hv
      dsimp only [σ] at he
      rw [mix_re,pure_test,show ∀ x y : ℝ, x - ((1-p)*x + p*y) = p*(x-y) by intros; ring,
        abs_mul,abs_of_nonneg hp] at he
      exact (le_div_iff₀ h).mpr (by rw [mul_comm]; exact he)
  refine ⟨?_,(root_laws (sq_nonneg ‖ψ - projection a b ψ‖)).2.2,?_⟩
  · rw [singular_distance hψ (normal_mix hp hp' (normal_pure hψ) (normal_trial ha hb)),
      mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    rw [sharp_trial_distance ha hb ho hψ] at hd
    exact hd
  · nlinarith [sq_nonneg (‖⟪a,ψ⟫‖ - ‖⟪b,ψ⟫‖),residual_sq ha hb ho hψ,sum_bound ha hb ho hψ]

#print axioms sharp_upper
#print axioms trial_vector
#print axioms sharp_trial_distance
#print axioms sharp_trial
end Detector.Marginal
