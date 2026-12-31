import VarianceTestGroup
import CompactSpectrum

/-! Eliminate the real diagonalization input by shifting the Hermitian
operator to a positive compact operator on finite-dimensional Hilbert space. -/
open Matrix Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000
namespace Detector.General.Variance
open Detector.Return Detector.Generator
variable {d : Type*} [Fintype d] [DecidableEq d]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

theorem compact_finite (A : H →L[ℂ] H) : SeqCompactOp A := by
  intro x hx
  have h : ∀ n, x n ∈ Metric.closedBall (0:H) 1 :=
    fun n => by simpa [Metric.mem_closedBall] using hx n
  obtain ⟨y,_,f,hf,ht⟩ := (isCompact_closedBall (0:H) 1).tendsto_subseq h
  exact ⟨A y,f,hf,(A.continuous.tendsto _).comp ht⟩

theorem hermitian_basis (A : H →L[ℂ] H) (h : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫) :
    ∃ (s : Set H) (b : HilbertBasis s ℂ H) (e : s → ℝ),
      ∀ i, A (b i) = (e i:ℂ) • b i := by
  let B := A + (‖A‖:ℂ) • ContinuousLinearMap.id ℂ H
  have hs (x y : H) : ⟪B x,y⟫ = ⟪x,B y⟫ := by
    simp only [B,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply,inner_add_left,inner_add_right,inner_smul_left,
      inner_smul_right,Complex.conj_ofReal,h]
  have hp (x : H) : 0 ≤ (⟪x,B x⟫).re := by
    have hbound := (Complex.abs_re_le_norm ⟪x,A x⟫).trans <|
      (norm_inner_le_norm (𝕜 := ℂ) x (A x)).trans <|
        mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg _)
    simp only [B,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply,inner_add_right,inner_smul_right,Complex.add_re,
      Complex.re_ofReal_mul]
    have hre : (⟪x,x⟫).re = ‖x‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
    rw [hre]
    linarith only [(abs_le.mp hbound).1]
  obtain ⟨s,b,e,_,he⟩ := positive_diagonal (compact_finite B) hs hp
  refine ⟨s,b,fun i => e i - ‖A‖,fun i => ?_⟩
  have eq := he i
  simp only [B,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply] at eq
  rw [Complex.ofReal_sub,sub_smul,eq_sub_iff_add_eq]
  exact eq

def mOp (M : Matrix d d ℂ) := (Matrix.toEuclideanLin M).toContinuousLinearMap

theorem mOp_coord (M : Matrix d d ℂ) (x : EuclideanSpace ℂ d) (i : d) :
    mOp M x i = ∑ j, M i j * x j := rfl

theorem mOp_symm (M : Matrix d d ℂ) (h : ∀ i j, M j i = conj (M i j))
    (x y : EuclideanSpace ℂ d) : ⟪mOp M x,y⟫ = ⟪x,mOp M y⟫ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  simp only [RCLike.inner_apply,mOp_coord,map_sum,map_mul,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← h]
  ring

theorem hermitian_diagonal (M : Matrix d d ℂ) (h : ∀ i j, M j i = conj (M i j)) :
    RealDiagonalization M := by
  classical
  obtain ⟨s,b,e,he⟩ := hermitian_basis (mOp M) (mOp_symm M h)
  letI : Finite s := b.orthonormal.linearIndependent.finite
  letI : Fintype s := Fintype.ofFinite _
  let σ : d ≃ s := Fintype.equivOfCardEq
    ((finrank_euclideanSpace (𝕜 := ℂ) (ι := d)).symm.trans
    (Module.finrank_eq_card_basis b.toOrthonormalBasis.toBasis))
  let v := fun i => b (σ i)
  let E := fun i => e (σ i)
  let X : Matrix d d ℂ := fun i j => v j i
  let Y : Matrix d d ℂ := fun i j => conj (v i j)
  have hxy : Y * X = 1 := by
    ext i j
    have ho : Orthonormal ℂ v := b.orthonormal.comp σ σ.injective
    have hij := (orthonormal_iff_ite.mp ho) i j
    rw [PiLp.inner_apply] at hij
    rw [Matrix.mul_apply,Matrix.one_apply,← hij]
    apply Finset.sum_congr rfl
    intro l _
    rw [RCLike.inner_apply,mul_comm]
  have hyx := Matrix.mul_eq_one_comm.mp hxy
  have hm : M * X = X * diagonal (fun i => (E i:ℂ)) := by
    ext i j
    have h₁ : mOp M (v j) i = ((E j:ℂ) • v j) i :=
      congrArg (fun z : EuclideanSpace ℂ d => z i) (he (σ j))
    rw [Matrix.mul_apply,Matrix.mul_diagonal,mul_comm]
    exact h₁
  exact ⟨E,X,Y,hyx,hxy,by rw [← hm,Matrix.mul_assoc,hyx,Matrix.mul_one]⟩

variable [Nonempty d]
theorem finite_hermitian_returns (A B : Matrix d d ℂ)
    (ha : ∀ i j, A j i = conj (A i j)) (hb : ∀ i j, B j i = conj (B i j))
    (hn : ¬ ∃ z : ℂ, B = z • 1)
    (W : ℝ → ℝ → EuclideanSpace ℂ d ≃ₗᵢ[ℂ] EuclideanSpace ℂ d)
    (hW : ∀ t : ℝ, Autonomous (action (A + t • B)) (W t))
    {T : ℝ} (ht : 0 < T) (l r : ℝ) :
    {t ∈ Set.Icc l r | ∃ z : ℂ, ∀ x, W t T x = z • x}.Finite := by
  refine finite_group_returns A B hb hn (fun t => hermitian_diagonal _ ?_) W hW ht l r
  intro i j
  simp only [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,map_add,map_mul,
    Complex.conj_ofReal]
  rw [ha i j,hb i j]

#print axioms compact_finite
#print axioms hermitian_basis
#print axioms mOp_coord
#print axioms mOp_symm
#print axioms hermitian_diagonal
#print axioms finite_hermitian_returns
end Detector.General.Variance
