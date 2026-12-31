import TwoLimits

/-! Factorization of a positive bounded operator. For a contraction D,
A ↦ (D + A²)/2 converges from zero by comparison with the scalar recurrence
s ↦ (1 + s²)/2. With D = 1 − σ/C this gives a self-adjoint square root of σ,
including when its kernel is nontrivial. -/
noncomputable section
open Filter Topology
open scoped ComplexInnerProductSpace
namespace Detector.Return

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def scalarStep : ℕ → ℝ
  | 0 => 0
  | n+1 => (1 + scalarStep n * scalarStep n) / 2

private theorem scalarStep_bounds (n : ℕ) : 0 ≤ scalarStep n ∧ scalarStep n ≤ 1 := by
  induction n with
  | zero => simp [scalarStep]
  | succ n ih =>
    rw [scalarStep]
    constructor <;> nlinarith [ih.1,ih.2]

private theorem scalarStep_mono : Monotone scalarStep := by
  apply monotone_nat_of_le_succ
  intro n
  rw [scalarStep]
  nlinarith [sq_nonneg (1-scalarStep n)]

private def opStep (D : H →L[ℂ] H) : ℕ → H →L[ℂ] H
  | 0 => 0
  | n+1 => ((1/2 : ℝ):ℂ) • (D + opStep D n * opStep D n)

private theorem opStep_bound (D : H →L[ℂ] H) (hd : ‖D‖ ≤ 1) (n : ℕ) :
    ‖opStep D n‖ ≤ scalarStep n := by
  induction n with
  | zero => simp [opStep,scalarStep]
  | succ n ih =>
    rw [opStep,scalarStep]
    rw [norm_smul ((1/2:ℝ):ℂ) (D + opStep D n * opStep D n),Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    rw [one_div, div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (norm_add_le _ _).trans (add_le_add hd ((norm_mul_le _ _).trans
      (mul_self_le_mul_self (norm_nonneg _) ih)))

private theorem opStep_diff (D : H →L[ℂ] H) (hd : ‖D‖ ≤ 1)
    (m n : ℕ) (hn : n ≤ m) :
    ‖opStep D m - opStep D n‖ ≤ scalarStep m - scalarStep n := by
  induction n generalizing m with
  | zero => simpa only [opStep,scalarStep,sub_zero] using opStep_bound D hd m
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hl := Nat.le_of_succ_le_succ hn
      have h := ih m hl
      let A := opStep D m
      let B := opStep D n
      have ha : ‖A * (A-B)‖ ≤ scalarStep m * (scalarStep m - scalarStep n) :=
        (norm_mul_le _ _).trans (mul_le_mul (opStep_bound D hd m) h
          (norm_nonneg _) (scalarStep_bounds m).1)
      have hb : ‖(A-B) * B‖ ≤ (scalarStep m - scalarStep n) * scalarStep n :=
        (norm_mul_le _ _).trans (mul_le_mul h (opStep_bound D hd n)
          (norm_nonneg _) (sub_nonneg.mpr (scalarStep_mono hl)))
      have eq : A*A - B*B = A*(A-B) + (A-B)*B := by
        rw [mul_sub,sub_mul,sub_add_sub_cancel]
      rw [opStep,opStep,← smul_sub,add_sub_add_left_eq_sub,
        norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num)]
      change 1/2 * ‖A*A-B*B‖ ≤ _
      rw [eq]
      apply (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ha hb))
        (by norm_num : (0:ℝ) ≤ 1/2)).trans
      rw [scalarStep,scalarStep]
      exact le_of_eq (by ring)

private theorem opStep_limit [CompleteSpace H] (D : H →L[ℂ] H) (hd : ‖D‖ ≤ 1) :
    ∃ A : H →L[ℂ] H, Tendsto (opStep D) atTop (𝓝 A) := by
  have hb : BddAbove (Set.range scalarStep) := by
    refine ⟨1,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (scalarStep_bounds n).2
  have hs := (tendsto_atTop_ciSup scalarStep_mono hb).cauchySeq
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff'.mp hs ε hε
  refine ⟨N,fun n hn => ?_⟩
  rw [dist_eq_norm]
  refine (opStep_diff D hd n N hn).trans_lt ?_
  simpa only [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (scalarStep_mono hn))] using hN n hn

private theorem opStep_symm (D : H →L[ℂ] H) (hs : ∀ v u, ⟪D v,u⟫ = ⟪v,D u⟫)
    (n : ℕ) (v u : H) : ⟪opStep D n v,u⟫ = ⟪v,opStep D n u⟫ := by
  induction n generalizing v u with
  | zero => simp [opStep]
  | succ n ih =>
    rw [opStep]
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.mul_apply,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
      inner_add_left,inner_add_right,hs,ih]

private theorem square_complement [CompleteSpace H] (D : H →L[ℂ] H)
    (hs : ∀ v u, ⟪D v,u⟫ = ⟪v,D u⟫) (hd : ‖D‖ ≤ 1) :
    ∃ S : H →L[ℂ] H, (∀ v u, ⟪S v,u⟫ = ⟪v,S u⟫) ∧ S * S = 1 - D := by
  obtain ⟨A,hA⟩ := opStep_limit D hd
  have ha (v : H) : Tendsto (fun n => opStep D n v) atTop (𝓝 (A v)) :=
    (ContinuousLinearMap.apply ℂ H v).continuous.continuousAt.tendsto.comp hA
  have hsym (v u : H) : ⟪A v,u⟫ = ⟪v,A u⟫ := by
    have ht := (ha v).inner (𝕜 := ℂ) (tendsto_const_nhds (x := u))
    simp only [opStep_symm D hs] at ht
    exact tendsto_nhds_unique ht (tendsto_const_nhds.inner (ha u))
  have heq : A = ((1/2:ℝ):ℂ) • (D + A*A) := by
    have ht : Tendsto (fun n => opStep D (n+1)) atTop (𝓝 A) :=
      hA.comp (tendsto_add_atTop_nat 1)
    simp only [opStep] at ht
    exact tendsto_nhds_unique ht (tendsto_const_nhds.smul
      (tendsto_const_nhds.add (hA.mul hA)))
  have hdbl : A + A = D + A*A := by
    calc
      _ = ((1/2:ℝ):ℂ) • (D + A*A) + ((1/2:ℝ):ℂ) • (D + A*A) :=
        congrArg₂ (· + ·) heq heq
      _ = _ := by rw [← add_smul,← Complex.ofReal_add,add_halves,Complex.ofReal_one,one_smul]
  refine ⟨1-A,?_,?_⟩
  · intro v u
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
      inner_sub_left,inner_sub_right,hsym]
  · rw [sub_mul,one_mul,mul_sub,mul_one,sub_sub,← add_sub_assoc,hdbl,add_sub_cancel_right]

private theorem complement_contraction (P : H →L[ℂ] H)
    (hs : ∀ v u, ⟪P v,u⟫ = ⟪v,P u⟫) (hp : ∀ v, 0 ≤ (⟪v,P v⟫).re) (hn : ‖P‖ ≤ 1) :
    ‖1-P‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply]
  have ht (v : H) : (⟪v,P v⟫).re ≤ ‖v‖^2 := by
    apply (Complex.re_le_norm _).trans
    apply (norm_inner_le_norm v (P v)).trans
    rw [sq]
    refine mul_le_mul_of_nonneg_left ((P.le_opNorm v).trans ?_) (norm_nonneg _)
    exact mul_le_of_le_one_left (norm_nonneg _) hn
  have h := hp (x-P x)
  have he : (⟪P x,P x⟫).re = ‖P x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,← hs x (P x),
    Complex.sub_re, Complex.sub_re, Complex.sub_re, he] at h
  have hl : ‖x - P x‖^2 ≤ ‖x‖^2 := by
    rw [norm_sub_sq (𝕜 := ℂ)]
    change ‖x‖^2 - 2 * (⟪x,P x⟫).re + ‖P x‖^2 ≤ _
    linarith [ht (P x),hp x]
  exact le_of_sq_le_sq hl (norm_nonneg _)

/-- Self-adjoint factorization of an arbitrary positive bounded operator.
The factorization alone suffices to construct the ensemble. -/
theorem operator_root [CompleteSpace H] (σ : H →L[ℂ] H)
    (hs : ∀ v u, ⟪σ v,u⟫ = ⟪v,σ u⟫) (hp : ∀ v, 0 ≤ (⟪v,σ v⟫).re) :
    ∃ R : H →L[ℂ] H, (∀ v u, ⟪R v,u⟫ = ⟪v,R u⟫) ∧ ∀ v, R (R v) = σ v := by
  let C := 1 + ‖σ‖
  have hc : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)
  let P := ((C⁻¹:ℝ):ℂ) • σ
  have hP (v u : H) : ⟪P v,u⟫ = ⟪v,P u⟫ := by
    simp only [P,ContinuousLinearMap.smul_apply,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,hs]
  have hpos (v : H) : 0 ≤ (⟪v,P v⟫).re := by
    simp only [P,ContinuousLinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul]
    exact mul_nonneg (inv_nonneg.mpr hc.le) (hp v)
  have hn : ‖P‖ ≤ 1 := by
    dsimp only [P]
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),
      ← div_eq_inv_mul,div_le_one hc]
    exact le_add_of_nonneg_left zero_le_one
  have hD (v u : H) : ⟪(1-P) v,u⟫ = ⟪v,(1-P) u⟫ := by
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
      inner_sub_left,inner_sub_right,hP]
  obtain ⟨S,hS,hSS⟩ := square_complement (1-P) hD (complement_contraction P hP hpos hn)
  rw [sub_sub_cancel] at hSS
  refine ⟨(Real.sqrt C:ℂ) • S, ?_, ?_⟩
  · intro v u
    simp only [ContinuousLinearMap.smul_apply,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,hS]
  · intro v
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,map_smul,
      smul_smul,← Complex.ofReal_mul,Real.mul_self_sqrt hc.le,← ContinuousLinearMap.mul_apply,hSS]
    change (C:ℂ) • (((C⁻¹ : ℝ):ℂ) • σ v) = _
    rw [smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ hc.ne',Complex.ofReal_one,one_smul]

#print axioms operator_root
end Detector.Return
end
