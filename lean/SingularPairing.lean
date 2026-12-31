import SingularTests

/-! Trace pairing via absolutely summable diagonal entries in any
Hilbert basis. The supremum is over the full operator unit ball. -/
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Return.SingularSystem
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι : Type*} {κ : Type*} {p : ι → ℝ} {e : ι → H} {σ : H →L[ℂ] H} {ψ : H}

private theorem squares (b : HilbertBasis κ ℂ H) (x : H) :
    HasSum (fun j => ‖⟪x,b j⟫‖^2) (‖x‖^2) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  apply (Complex.hasSum_re (b.hasSum_inner_mul_inner x x)).congr_fun
  intro j
  rw [← inner_conj_symm (b j) x,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

private theorem square_sum (b : HilbertBasis κ ℂ H) (x : ι → H)
    (hp : ∀ i, 0 ≤ p i) (hs : Summable p) (hx : ∀ i, ‖x i‖ ≤ 1) :
    Summable (fun ij : ι × κ => p ij.1 * ‖⟪x ij.1,b ij.2⟫‖^2) := by
  refine (summable_prod_of_nonneg (fun ij => mul_nonneg (hp ij.1) (sq_nonneg _))).mpr
    ⟨fun i => ((squares b (x i)).mul_left (p i)).summable, ?_⟩
  apply Summable.of_nonneg_of_le _ _ hs
  · intro i
    rw [((squares b (x i)).mul_left (p i)).tsum_eq]
    exact mul_nonneg (hp i) (sq_nonneg _)
  · intro i
    rw [((squares b (x i)).mul_left (p i)).tsum_eq]
    exact mul_le_of_le_one_right (hp i) (pow_le_one₀ (norm_nonneg _) (hx i))

variable {X : H →L[ℂ] H} {E : HilbertBasis ι ℂ H} {s : ι → ℝ}
variable (h : SingularSystem X E s)
include h

theorem left_bound (i : ι) : ‖leftVec X E s i‖ ≤ 1 := by
  rw [leftVec,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (h.nonneg i),h.size]
  by_cases hi : s i = 0
  · simp [hi]
  · exact (inv_mul_cancel₀ hi).le

set_option maxHeartbeats 900000 in
theorem pairing (b : HilbertBasis κ ℂ H) (hs : Summable s)
    (A : H →L[ℂ] H) (hA : ‖A‖ ≤ 1) :
    HasSum (fun j => ⟪b j,A (X (b j))⟫) (∑' i, (s i:ℂ) * ⟪E i,A (leftVec X E s i)⟫) := by
  let p := s
  let e : ι → H := E
  let u := leftVec X E s
  have hp : ∀ i, 0 ≤ p i := h.nonneg
  have he : ∀ i, ‖e i‖ = 1 := E.orthonormal.norm_eq_one
  have hv (v : H) : HasSum (fun i => (p i:ℂ) • (⟪e i,v⟫ • u i)) (X v) := by
    apply (X.hasSum (E.hasSum_repr v)).congr_fun
    intro i
    rw [map_smul,HilbertBasis.repr_apply_apply,smul_comm (p i:ℂ),h.recover]
  let f : ι × κ → ℂ := fun ij =>
    (p ij.1 : ℂ) * (⟪e ij.1,b ij.2⟫ * ⟪b ij.2,A (u ij.1)⟫)
  have hm : Summable f := by
    have ha := square_sum b e hp hs (fun i => (he i).le)
    have hb := square_sum b (fun i => A (u i)) hp hs
      (fun i => (A.le_opNorm _).trans (mul_le_one₀ hA (norm_nonneg _) (h.left_bound i)))
    refine Summable.of_norm_bounded _ (ha.add hb) ?_
    rintro ⟨i,j⟩
    dsimp [f]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp i),norm_mul,
      norm_inner_symm (b j) (A (u i)),← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hp i)
    nlinarith [sq_nonneg (‖⟪e i,b j⟫‖ - ‖⟪A (u i),b j⟫‖)]
  have hr : HasSum (fun i => (p i:ℂ)*⟪e i,A (u i)⟫) (∑' ij, f ij) :=
    hm.hasSum.prod_fiberwise (fun i => (b.hasSum_inner_mul_inner (e i) (A (u i))).mul_left _)
  rw [hr.tsum_eq]
  have hswap : HasSum (fun ji : κ × ι => f (ji.2,ji.1)) (∑' ij, f ij) :=
    (Equiv.prodComm κ ι).hasSum_iff.mpr hm.hasSum
  apply hswap.prod_fiberwise
  intro j
  apply ((innerSL ℂ (b j)).hasSum (A.hasSum (hv (b j)))).congr_fun
  intro i
  simp only [f,map_smul,innerSL_apply,inner_smul_right,smul_eq_mul]

theorem bound (b : HilbertBasis κ ℂ H) (hs : Summable s)
    (A : H →L[ℂ] H) (hA : ‖A‖ ≤ 1) :
    ‖∑' j, ⟪b j,A (X (b j))⟫‖ ≤ ∑' i, s i := by
  rw [(h.pairing b hs A hA).tsum_eq]
  have hb (i : ι) : ‖(s i:ℂ) * ⟪E i,A (leftVec X E s i)⟫‖ ≤ s i := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.nonneg i)]
    refine mul_le_of_le_one_right (h.nonneg _) ((norm_inner_le_norm _ _).trans ?_)
    rw [E.orthonormal.norm_eq_one,one_mul]
    exact (A.le_opNorm _).trans (mul_le_one₀ hA (norm_nonneg _) (h.left_bound i))
  exact (Summable.of_norm_bounded _ hs hb).hasSum.norm_le_of_bounded hs.hasSum hb

#print axioms left_bound
#print axioms pairing
#print axioms bound
end Detector.Return.SingularSystem
