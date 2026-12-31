import TraceDual

/-! Trace pairing via absolutely summable diagonal entries in any
Hilbert basis. The supremum is over the full operator unit ball. -/
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι : Type} {κ : Type*} {p : ι → ℝ} {e : ι → H} {σ : H →L[ℂ] H} {ψ : H}

private theorem squares (b : HilbertBasis κ ℂ H) (x : H) :
    HasSum (fun j => ‖⟪x,b j⟫‖^2) (‖x‖^2) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  apply (Complex.hasSum_re (b.hasSum_inner_mul_inner x x)).congr_fun
  intro j
  rw [← inner_conj_symm (b j) x,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

private theorem square_sum (b : HilbertBasis κ ℂ H) (x : ι → H)
    (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1) (hx : ∀ i, ‖x i‖ ≤ 1) :
    Summable (fun ij : ι × κ => p ij.1 * ‖⟪x ij.1,b ij.2⟫‖^2) := by
  refine (summable_prod_of_nonneg (fun ij => mul_nonneg (hp ij.1) (sq_nonneg _))).mpr
    ⟨fun i => ((squares b (x i)).mul_left (p i)).summable, ?_⟩
  apply Summable.of_nonneg_of_le _ _ hs.summable
  · intro i
    rw [((squares b (x i)).mul_left (p i)).tsum_eq]
    exact mul_nonneg (hp i) (sq_nonneg _)
  · intro i
    rw [((squares b (x i)).mul_left (p i)).tsum_eq]
    exact mul_le_of_le_one_right (hp i) (pow_le_one₀ (norm_nonneg _) (hx i))

set_option maxHeartbeats 900000 in
theorem trace_pairing (b : HilbertBasis κ ℂ H)
    (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1) (he : ∀ i, ‖e i‖ = 1)
    (hv : ∀ v, HasSum (fun i => (p i : ℂ) • (⟪e i,v⟫ • e i)) (σ v))
    (A : H →L[ℂ] H) (hA : ‖A‖ ≤ 1) :
    HasSum (fun j => ⟪b j,A (σ (b j))⟫) (∑' i, (p i:ℂ) * ⟪e i,A (e i)⟫) := by
  let f : ι × κ → ℂ := fun ij =>
    (p ij.1 : ℂ) * (⟪e ij.1,b ij.2⟫ * ⟪b ij.2,A (e ij.1)⟫)
  have hm : Summable f := by
    have ha := square_sum b e hp hs (fun i => (he i).le)
    have hb := square_sum b (fun i => A (e i)) hp hs
      (fun i => (A.le_opNorm _).trans (by rw [he,mul_one]; exact hA))
    refine Summable.of_norm_bounded _ (ha.add hb) ?_
    rintro ⟨i,j⟩
    dsimp [f]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp i),norm_mul,
      norm_inner_symm (b j) (A (e i)),← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hp i)
    nlinarith [sq_nonneg (‖⟪e i,b j⟫‖ - ‖⟪A (e i),b j⟫‖)]
  have hr : HasSum (fun i => (p i:ℂ)*⟪e i,A (e i)⟫) (∑' ij, f ij) :=
    hm.hasSum.prod_fiberwise (fun i => (b.hasSum_inner_mul_inner (e i) (A (e i))).mul_left _)
  rw [hr.tsum_eq]
  have hswap : HasSum (fun ji : κ × ι => f (ji.2,ji.1)) (∑' ij, f ij) :=
    (Equiv.prodComm κ ι).hasSum_iff.mpr hm.hasSum
  apply hswap.prod_fiberwise
  intro j
  apply ((innerSL ℂ (b j)).hasSum (A.hasSum (hv (b j)))).congr_fun
  intro i
  simp only [f,map_smul,innerSL_apply,inner_smul_right,smul_eq_mul]

def rankOne (ψ : H) : H →L[ℂ] H := (innerSL ℂ ψ).smulRight ψ

/-- Trace norm by bounded-operator duality. Used here on differences of
positive unit-trace operators, for which every tested series converges. -/
def traceNorm (b : HilbertBasis κ ℂ H) (X : H →L[ℂ] H) : ℝ :=
  sSup {r : ℝ | ∃ A : H →L[ℂ] H, ‖A‖ ≤ 1 ∧ r = ‖∑' j, ⟪b j,A (X (b j))⟫‖}

theorem trace_series (b : HilbertBasis κ ℂ H)
    (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1) (he : ∀ i, ‖e i‖ = 1)
    (hv : ∀ v, HasSum (fun i => (p i : ℂ) • (⟪e i,v⟫ • e i)) (σ v))
    (ψ : H) (A : H →L[ℂ] H) (hA : ‖A‖ ≤ 1) :
    HasSum (fun j => ⟪b j,A ((rankOne ψ - σ) (b j))⟫)
      (⟪ψ,A ψ⟫ - ∑' i, (p i:ℂ)*⟪e i,A (e i)⟫) := by
  apply ((b.hasSum_inner_mul_inner ψ (A ψ)).sub (trace_pairing b hp hs he hv A hA)).congr_fun
  intro j
  simp only [rankOne,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smulRight_apply,
    innerSL_apply,map_sub,map_smul,inner_sub_right,inner_smul_right]

theorem trace_norm_eq [CompleteSpace H] (b : HilbertBasis κ ℂ H) (hψ : ‖ψ‖ = 1)
    (hσ : NormalState σ) : traceNorm b (rankOne ψ - σ) = 2 * distance ψ σ := by
  obtain ⟨_,ι,_,p,e,hp,hs,he,hv⟩ := hσ
  rw [← trace_dual hψ hp hs he hv]
  unfold traceNorm dualTests
  congr 1
  ext r
  constructor
  · rintro ⟨A,hA,rfl⟩
    exact ⟨A,hA,congrArg norm (trace_series b hp hs he hv ψ A hA).tsum_eq⟩
  · rintro ⟨A,hA,rfl⟩
    exact ⟨A,hA,congrArg norm (trace_series b hp hs he hv ψ A hA).tsum_eq.symm⟩

#print axioms trace_pairing
#print axioms trace_series
#print axioms trace_norm_eq
end Detector.Return
