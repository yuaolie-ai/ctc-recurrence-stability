import VarianceTest
import AffineEvolutionDomain

/-!
# Physical group version of the spectral-variance test

The finite-dimensional real diagonalization of the Hamiltonian is
supplied. The eigenphases of the physical group are then proved, not
postulated, using its infinitesimal generator on the columns of the
given spectral matrix.
-/
open Matrix
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1300000
namespace Detector.General.Variance
open Detector.Return Detector.Generator
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {K : H → H → Prop} {G : ℝ → H ≃ₗᵢ[ℂ] H}

theorem eigenphase (hG : Autonomous K G) {v : H} {E : ℝ} (hv : K v ((E:ℂ) • v))
    (T : ℝ) : G T v = phase T E • v := by
  let f := fun t : ℝ => Complex.exp (((t*E:ℝ):ℂ) * Complex.I) • G t v
  have df (t : ℝ) : HasDerivAt f 0 t := by
    have hd := (hG.domain hv t).2
    rw [map_smul] at hd
    have he := ((((hasDerivAt_id' t).mul_const E).ofReal_comp).mul_const Complex.I).cexp
    convert he.smul hd using 1
    simp only [one_mul]
    module
  have hh := is_const_of_deriv_eq_zero (fun t => (df t).differentiableAt)
    (fun t => (df t).deriv) T 0
  simp only [f,zero_mul,Complex.ofReal_zero,Complex.exp_zero,one_smul,hG.zero] at hh
  rw [phase,neg_mul,Complex.ofReal_neg,neg_mul,Complex.exp_neg,← hh,
    inv_smul_smul₀ (Complex.exp_ne_zero _),hh]

variable {d : Type*} [Fintype d] [DecidableEq d]

def action (M : Matrix d d ℂ) (x y : EuclideanSpace ℂ d) : Prop :=
  ∀ i, y i = ∑ j, M i j * x j

def column (X : Matrix d d ℂ) (j : d) : EuclideanSpace ℂ d := fun i => X i j

omit [Fintype d] [DecidableEq d] in
theorem column_apply (X : Matrix d d ℂ) (j i : d) : column X j i = X i j := rfl

theorem column_ne {X Y : Matrix d d ℂ} (hy : Y * X = 1) (j : d) : column X j ≠ 0 := by
  intro h
  have he (k : d) : X k j = 0 := by
    rw [← column_apply X j k,h]
    rfl
  have hi := congrArg (fun M => M j j) hy
  simp only [Matrix.mul_apply,he,mul_zero,Finset.sum_const_zero,
    Matrix.one_apply_eq,zero_ne_one] at hi

theorem column_action {X Y : Matrix d d ℂ} (hy : Y * X = 1) (E : d → ℝ) (j : d) :
    action (X * diagonal (fun i => (E i:ℂ)) * Y) (column X j) ((E j:ℂ) • column X j) := by
  intro i
  simp only [PiLp.smul_apply,column_apply,smul_eq_mul]
  rw [← Matrix.mul_apply,mul_assoc _ Y X,hy,Matrix.mul_one,Matrix.mul_diagonal,mul_comm]

def RealDiagonalization (M : Matrix d d ℂ) : Prop :=
  ∃ (E : d → ℝ) (X Y : Matrix d d ℂ), X * Y = 1 ∧ Y * X = 1 ∧
    M = X * diagonal (fun i => (E i : ℂ)) * Y

theorem scalar_endpoint {M : Matrix d d ℂ} {T : ℝ}
    (hd : RealDiagonalization M)
    {W : ℝ → EuclideanSpace ℂ d ≃ₗᵢ[ℂ] EuclideanSpace ℂ d}
    (hW : Autonomous (action M) W)
    (hz : ∃ z : ℂ, ∀ x, W T x = z • x) :
    ∃ U, SpectralEndpoint T M U ∧ ∃ z : ℂ, U = z • 1 := by
  obtain ⟨E,X,Y,hx,hy,rfl⟩ := hd
  obtain ⟨z,hz⟩ := hz
  have he (j : d) : phase T (E j) = z :=
    smul_left_injective ℂ (column_ne hy j)
      ((eigenphase hW (column_action hy E j) T).symm.trans (hz _))
  refine ⟨_, ⟨E,X,Y,hx,hy,rfl,rfl⟩, z, ?_⟩
  have hh : diagonal (fun i => phase T (E i)) = z • (1 : Matrix d d ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst j
      rw [diagonal_apply_eq,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,he]
    · rw [diagonal_apply_ne _ hij,Matrix.smul_apply,Matrix.one_apply_ne hij,smul_zero]
  rw [hh,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hx]

variable [Nonempty d]

/-- Scalar endpoints of the autonomous unitary pencil are locally
finite. Diagonalizers may be chosen independently at each parameter. -/
theorem finite_group_returns (A B : Matrix d d ℂ)
    (h : ∀ i j, B j i = conj (B i j)) (hn : ¬ ∃ z : ℂ, B = z • 1)
    (hd : ∀ t : ℝ, RealDiagonalization (A + t • B))
    (W : ℝ → ℝ → EuclideanSpace ℂ d ≃ₗᵢ[ℂ] EuclideanSpace ℂ d)
    (hW : ∀ t : ℝ, Autonomous (action (A + t • B)) (W t))
    {T : ℝ} (ht : 0 < T) (l r : ℝ) :
    {t ∈ Set.Icc l r | ∃ z : ℂ, ∀ x, W t T x = z • x}.Finite := by
  refine (finite_returns A B h hn ht l r).subset ?_
  exact fun t hh => ⟨hh.1,scalar_endpoint (hd t) (hW t) hh.2⟩

#print axioms eigenphase
#print axioms column_apply
#print axioms column_ne
#print axioms column_action
#print axioms scalar_endpoint
#print axioms finite_group_returns
end Detector.General.Variance
