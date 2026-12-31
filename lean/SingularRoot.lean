import SingularTests

/-! The modulus of a trace-class operator. The series of weighted
eigenprojections converges in operator norm. Its sum is the unique
positive square root of X*X and its trace is the sum of singular values. -/
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Return

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι κ : Type*} {X R : H →L[ℂ] H} {e : HilbertBasis ι ℂ H} {s : ι → ℝ}

def IsModulus (X R : H →L[ℂ] H) : Prop :=
  (∀ v u, ⟪R v,u⟫ = ⟪v,R u⟫) ∧ (∀ v, 0 ≤ (⟪v,R v⟫).re) ∧
    ∀ v u, ⟪R v,R u⟫ = ⟪X v,X u⟫

namespace SingularSystem

private def projector (e : HilbertBasis ι ℂ H) (s : ι → ℝ) (i : ι) : H →L[ℂ] H :=
  (s i:ℂ) • (innerSL ℂ (e i)).smulRight (e i)

private theorem projector_apply (i : ι) (x : H) :
    projector e s i x = (s i:ℂ) • (⟪e i,x⟫ • e i) := rfl

private theorem projector_bound (h : SingularSystem X e s) (i : ι) :
    ‖projector e s i‖ ≤ s i := by
  apply ContinuousLinearMap.opNorm_le_bound _ (h.nonneg i)
  intro v
  rw [projector_apply,norm_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (h.nonneg i),e.orthonormal.norm_eq_one,mul_one]
  apply mul_le_mul_of_nonneg_left _ (h.nonneg i)
  simpa only [e.orthonormal.norm_eq_one,one_mul] using norm_inner_le_norm (𝕜 := ℂ) (e i) v

private theorem weighted_diagonal [CompleteSpace H] (h : SingularSystem X e s)
    (hs : Summable s) : ∃ R : H →L[ℂ] H, ∀ i, R (e i) = (s i : ℂ) • e i := by
  have hp : Summable (projector e s) := Summable.of_norm_bounded _ hs (projector_bound h)
  obtain ⟨R,hR⟩ := hp
  refine ⟨R,fun i => ?_⟩
  have hv := (ContinuousLinearMap.apply ℂ H (e i)).hasSum hR
  change HasSum (fun j => projector e s j (e i)) (R (e i)) at hv
  have hs' : ∀ j, j ≠ i → projector e s j (e i) = 0 := by
    intro j hji
    rw [projector_apply,e.orthonormal.inner_eq_zero hji,zero_smul,smul_zero]
  rw [hv.unique (hasSum_single i hs'),projector_apply,inner_self_eq_norm_sq_to_K,
    e.orthonormal.norm_eq_one]
  simp

private theorem diagonal_form (he : ∀ i, R (e i) = (s i:ℂ) • e i) (v : H) :
    HasSum (fun i => s i * ‖⟪v,e i⟫‖^2) (⟪v,R v⟫).re := by
  apply (Complex.hasSum_re ((innerSL ℂ v).hasSum (R.hasSum (e.hasSum_repr v)))).congr_fun
  intro i
  rw [map_smul,HilbertBasis.repr_apply_apply,he,smul_comm,innerSL_apply,
    inner_smul_right,inner_smul_right,Complex.re_ofReal_mul,
    ← inner_conj_symm v (e i),Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,
    inner_conj_symm,norm_inner_symm]

private theorem modulus_of_diagonal (h : SingularSystem X e s)
    (he : ∀ i, R (e i) = (s i:ℂ) • e i) : IsModulus X R := by
  have hc (i : ι) (v : H) : ⟪e i,R v⟫ = (s i:ℂ) * ⟪e i,v⟫ := by
    classical
    apply ((innerSL ℂ (e i)).hasSum (R.hasSum (e.hasSum_repr v))).unique
    apply (hasSum_ite_eq i _).congr_fun
    intro j
    rw [map_smul,HilbertBasis.repr_apply_apply,he,innerSL_apply,inner_smul_right,
      inner_smul_right]
    by_cases hji : j = i
    · subst j
      simp [inner_self_eq_norm_sq_to_K,e.orthonormal.norm_eq_one,mul_comm]
    · rw [if_neg hji,e.orthonormal.inner_eq_zero (Ne.symm hji),mul_zero,mul_zero]
  refine ⟨?_,fun v => (diagonal_form he v).nonneg
    (fun i => mul_nonneg (h.nonneg i) (sq_nonneg _)),?_⟩
  · intro v u
    apply (e.hasSum_inner_mul_inner (R v) u).unique
    apply (e.hasSum_inner_mul_inner v (R u)).congr_fun
    intro i
    rw [hc,← inner_conj_symm (R v) (e i),hc,map_mul,Complex.conj_ofReal,inner_conj_symm]
    ring
  · intro v u
    apply ((innerSL ℂ (R v)).hasSum (R.hasSum (e.hasSum_repr u))).unique
    apply ((innerSL ℂ (X v)).hasSum (X.hasSum (e.hasSum_repr u))).congr_fun
    intro i
    simp only [map_smul,innerSL_apply,inner_smul_right,smul_eq_mul]
    rw [← inner_conj_symm (R v) (R (e i)),← inner_conj_symm (X v) (X (e i)),h.gram,
      he,inner_smul_left,Complex.conj_ofReal,hc,sq,mul_assoc]

theorem modulus_diagonal (h : SingularSystem X e s) (hr : IsModulus X R) (i : ι) :
    R (e i) = (s i:ℂ) • e i := by
  rcases (h.nonneg i).eq_or_lt with hz|hp
  · have hx : X (e i) = 0 := norm_eq_zero.mp ((h.size i).trans hz.symm)
    have hn := hr.2.2 (e i) (e i)
    rw [hx,inner_zero_left,inner_self_eq_zero] at hn
    simp [hn,← hz]
  have hsq : R (R (e i)) = (s i:ℂ)^2 • e i := by
    apply ext_inner_right ℂ
    intro x
    rw [hr.1,hr.2.2,h.gram,inner_smul_left,map_pow,Complex.conj_ofReal]
  let z := R (e i) - (s i:ℂ) • e i
  have hz : R z = -(s i:ℂ) • z := by
    dsimp only [z]
    rw [map_sub,map_smul,hsq,neg_smul,smul_sub,smul_smul,sq,neg_sub]
  have hpos := hr.2.1 z
  have hn : (⟪z,z⟫).re = ‖z‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [hz,inner_smul_right,neg_mul,Complex.neg_re,Complex.re_ofReal_mul,hn] at hpos
  apply sub_eq_zero.mp
  change z = 0
  by_contra hne
  exact (not_lt.mpr hpos) (neg_neg_of_pos (mul_pos hp (pow_pos (norm_pos_iff.mpr hne) 2)))

theorem modulus [CompleteSpace H] (h : SingularSystem X e s) (hs : Summable s) :
    ∃! R : H →L[ℂ] H, IsModulus X R := by
  obtain ⟨R,he⟩ := weighted_diagonal h hs
  refine ⟨R,modulus_of_diagonal h he,?_⟩
  intro Q hQ
  apply ContinuousLinearMap.ext
  intro v
  apply (Q.hasSum (e.hasSum_repr v)).unique
  apply (R.hasSum (e.hasSum_repr v)).congr_fun
  intro i
  rw [map_smul,map_smul,h.modulus_diagonal hQ,he]

theorem modulus_trace (h : SingularSystem X e s) (hs : Summable s)
    {R : H →L[ℂ] H} (hr : IsModulus X R) (b : HilbertBasis κ ℂ H) :
    HasSum (fun i => ⟪b i,R (b i)⟫) ((∑' i, s i:ℝ):ℂ) := by
  have ht : HasSum (fun j => (⟪b j,R (b j)⟫).re) (∑' i, s i) := by
    refine exchange_nonnegative (f := fun i j => s i * ‖⟪b j,e i⟫‖^2)
      (fun i _ => mul_nonneg (h.nonneg i) (sq_nonneg _)) ?_
      (fun j => diagonal_form (h.modulus_diagonal hr) (b j)) hs.hasSum
    intro i
    simpa only [e.orthonormal.norm_eq_one,one_pow,mul_one]
      using (basis_sum_sq b (e i)).mul_left (s i)
  apply (Complex.hasSum_ofReal.mpr ht).congr_fun
  intro i
  have him := congrArg Complex.im (inner_conj_symm (R (b i)) (b i))
  rw [hr.1,Complex.conj_im] at him
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)

#print axioms modulus_diagonal
#print axioms modulus
#print axioms modulus_trace
end SingularSystem
end Detector.Return
end
