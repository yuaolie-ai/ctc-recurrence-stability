import CompactDef

/-! The image of the unit ball under a Hilbert–Schmidt operator is
relatively compact. We use the countable support of the adjoint's
square-summable columns and Parseval, with no separability assumption. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {κ : Type*} {X σ : H →L[ℂ] H}

theorem SeqCompactOp.comp_left (hc : SeqCompactOp X) (A : H →L[ℂ] H) :
    SeqCompactOp (A.comp X) := by
  intro x hx
  obtain ⟨y,φ,hφ,ht⟩ := hc x hx
  exact ⟨A y,φ,hφ,(A.continuous.tendsto y).comp ht⟩

private theorem subseq_coordinates (z : ℕ → κ → ℂ) (f : κ → ℝ)
    (hf : Summable fun i => f i ^ 2) (hz : ∀ n i, ‖z n i‖ ≤ f i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∃ a : ℂ, Tendsto (fun n => z (φ n) i) atTop (𝓝 a) := by
  let J := Function.support fun i => f i ^ 2
  letI : Countable J := hf.countable_support.to_subtype
  let K := fun i : J => Metric.closedBall (0 : ℂ) (f i)
  letI : ∀ i, CompactSpace (K i) := fun i => isCompact_iff_compactSpace.mp
    (isCompact_closedBall _ _)
  let w : ℕ → ∀ i, K i := fun n i => ⟨z n i,by
    simpa only [K,Metric.mem_closedBall,dist_zero_right] using hz n i⟩
  obtain ⟨a,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq w
  refine ⟨φ,hφ,fun i => ?_⟩
  by_cases h : f i = 0
  · have he (n : ℕ) : z n i = 0 := norm_le_zero_iff.mp ((hz n i).trans h.le)
    exact ⟨0, by simp [he]⟩
  · let j : J := ⟨i,pow_ne_zero 2 h⟩
    exact ⟨(a j).val,(continuous_subtype_val.tendsto _).comp (tendsto_pi_nhds.mp ht j)⟩

private theorem coord_cauchy (b : HilbertBasis κ ℂ H) (x : ℕ → H) (f : κ → ℝ)
    (hf : Summable fun i => f i ^ 2) (hx : ∀ n i, ‖⟪b i,x n⟫‖ ≤ f i)
    (ht : ∀ i, ∃ a : ℂ, Tendsto (fun n => ⟪b i,x n⟫) atTop (𝓝 a)) :
    CauchySeq x := by
  let g := fun p : ℕ × ℕ => fun i => ‖⟪b i,x p.1 - x p.2⟫‖ ^ 2
  have hg (i : κ) : Tendsto (fun p => g p i) atTop (𝓝 0) := by
    obtain ⟨a,ha⟩ := ht i
    have h₁ : Tendsto (@Prod.fst ℕ ℕ) atTop atTop :=
      tendsto_atTop.mpr fun n => eventually_atTop.mpr ⟨(n,n),fun _ h => h.1⟩
    have h₂ : Tendsto (@Prod.snd ℕ ℕ) atTop atTop :=
      tendsto_atTop.mpr fun n => eventually_atTop.mpr ⟨(n,n),fun _ h => h.2⟩
    simpa only [g,inner_sub_right,Function.comp_def,sub_self,norm_zero,
      zero_pow (by decide : 2 ≠ 0)] using ((ha.comp h₁).sub (ha.comp h₂)).norm.pow 2
  have hb (p : ℕ × ℕ) (i : κ) : ‖g p i‖ ≤ 4 * f i ^ 2 := by
    dsimp only [g]
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),inner_sub_right]
    have hl := (norm_sub_le _ _).trans (add_le_add (hx p.1 i) (hx p.2 i))
    exact (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans_eq (by ring)
  have ht' := tendsto_tsum_of_dominated_convergence (hf.mul_left 4) hg
    (Eventually.of_forall hb)
  have hs (p : ℕ × ℕ) : ∑' i, g p i = ‖x p.1 - x p.2‖ ^ 2 :=
    (basis_sum_sq b _).tsum_eq
  simp only [hs,tsum_zero] at ht'
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨p,hp⟩ := eventually_atTop.mp (ht'.eventually_lt_const (pow_pos hε 2))
  refine ⟨max p.1 p.2,fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  have hr : ‖x m - x n‖^2 < ε^2 :=
    hp (m,n) ⟨(le_max_left _ _).trans hm,(le_max_right _ _).trans hn⟩
  exact lt_of_not_ge fun he => (not_le.mpr hr) (pow_le_pow_left₀ hε.le he _)

variable [CompleteSpace H]

private theorem adjoint_summable (b : HilbertBasis κ ℂ H) (X : H →L[ℂ] H)
    (h : Summable fun i => ‖X (b i)‖^2) :
    Summable fun i => ‖ContinuousLinearMap.adjoint X (b i)‖^2 := by
  have hh : HasSum (fun i => ‖ContinuousLinearMap.adjoint X (b i)‖^2)
      (∑' i, ‖X (b i)‖^2) := by
    refine exchange_nonnegative (f := fun i j => ‖⟪b j, X (b i)⟫‖^2)
      (fun _ _ => sq_nonneg _) (fun _ => basis_sum_sq b _) ?_ h.hasSum
    intro j
    apply (basis_sum_sq b (ContinuousLinearMap.adjoint X (b j))).congr_fun
    intro i
    rw [ContinuousLinearMap.adjoint_inner_right,norm_inner_symm]
  exact hh.summable

theorem finite_trace_compact (b : HilbertBasis κ ℂ H) (X : H →L[ℂ] H)
    (h : Summable fun i => ‖X (b i)‖^2) : SeqCompactOp X := by
  intro x hx
  let f := fun i => ‖ContinuousLinearMap.adjoint X (b i)‖
  have hf : Summable fun i => f i ^ 2 := adjoint_summable b X h
  have hb (n : ℕ) (i : κ) : ‖⟪b i,X (x n)⟫‖ ≤ f i := by
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hx n))
  obtain ⟨φ,hφ,ht⟩ := subseq_coordinates (fun n i => ⟪b i,X (x n)⟫) f hf hb
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete
    (coord_cauchy b (fun n => X (x (φ n))) f hf (fun n => hb (φ n)) ht)
  exact ⟨y,φ,hφ,hy⟩

theorem dual_compact (b : HilbertBasis κ ℂ H) (X : H →L[ℂ] H)
    (h : ∀ A : H →L[ℂ] H, ‖A‖ ≤ 1 → Summable fun i => ⟪b i,A (X (b i))⟫) :
    SeqCompactOp X := by
  let A := ContinuousLinearMap.adjoint X
  let C := 1 + ‖A‖
  have hc : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)
  have hb : ‖((C⁻¹:ℝ):ℂ) • A‖ ≤ 1 := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),
      ← div_eq_inv_mul,div_le_one hc]
    exact le_add_of_nonneg_left zero_le_one
  apply finite_trace_compact b X
  apply ((Complex.hasSum_re (h _ hb).hasSum).summable.mul_left C).congr
  intro i
  dsimp only [A]
  rw [ContinuousLinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul,
    ContinuousLinearMap.adjoint_inner_right,mul_inv_cancel_left₀ hc.ne']
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem state_compact (hσ : NormalState σ) (ψ : H) : SeqCompactOp (rankOne ψ - σ) := by
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℂ H
  obtain ⟨_,ι,_,p,e,hp,hs,he,hv⟩ := hσ
  exact dual_compact b _ (fun A hA => (trace_series b hp hs he hv ψ A hA).summable)

#print axioms SeqCompactOp.comp_left
#print axioms finite_trace_compact
#print axioms dual_compact
#print axioms state_compact
end Detector.Return
end
