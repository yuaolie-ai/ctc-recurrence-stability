import HermitianTest

/-! Build the unique autonomous matrix groups before applying the finite
spectral-variance test. The input consists solely of the two matrices,
Hermiticity, a nonscalar direction and the proper period. -/
noncomputable section
namespace Detector.General.Variance
open Detector.Generator Detector.General.Affine
open scoped ComplexConjugate
set_option maxHeartbeats 1350000
variable {d : Type*} [Fintype d] [DecidableEq d]

private def idle (d : Type*) [Fintype d] (_ : ℝ) :=
  LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ d)

omit [DecidableEq d] in
private theorem idle_action : Autonomous (fun _ y => y = 0) (idle d) := by
  refine ⟨fun _ => rfl,fun _ _ _ => rfl,fun _ => continuous_const,fun x y => ?_⟩
  change y = 0 ↔ HasDerivAt (fun _ : ℝ => x) (-Complex.I • y) 0
  constructor
  · rintro rfl
    rw [smul_zero]
    exact hasDerivAt_const _ _
  · intro h
    have ht := h.unique (hasDerivAt_const (0:ℝ) x)
    exact (smul_eq_zero.mp ht).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)

theorem hermitian_group (M : Matrix d d ℂ) (h : ∀ i j, M j i = conj (M i j)) :
    ∃! G, Autonomous (action M) G := by
  have he : action M = fun x y => y - mOp M x = 0 := by
    funext x y
    rw [sub_eq_zero]
    apply propext
    exact ⟨fun hxy => PiLp.ext hxy,fun hxy i => by rw [hxy,mOp_coord]⟩
  rw [he]
  exact perturbed_unique idle_action (mOp M) (fun x y => (mOp_symm M h x y).symm)

variable [Nonempty d]
theorem finite_pencil (A B : Matrix d d ℂ)
    (ha : ∀ i j, A j i = conj (A i j)) (hb : ∀ i j, B j i = conj (B i j))
    (hn : ¬ ∃ z : ℂ, B = z • 1) {T : ℝ} (ht : 0 < T) :
    ∃! W : ℝ → ℝ → EuclideanSpace ℂ d ≃ₗᵢ[ℂ] EuclideanSpace ℂ d,
      (∀ t : ℝ, Autonomous (action (A + t • B)) (W t)) ∧
      ∀ l r : ℝ, {t ∈ Set.Icc l r | ∃ z : ℂ, ∀ x, W t T x = z • x}.Finite := by
  have hd (t : ℝ) : ∃! G, Autonomous (action (A + t • B)) G := by
    apply hermitian_group
    intro i j
    simp only [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,map_add,map_mul,
      Complex.conj_ofReal]
    rw [ha i j,hb i j]
  choose W hW using fun t => (hd t).exists
  exact ⟨W,⟨hW,finite_hermitian_returns A B ha hb hn W hW ht⟩,
    fun V hV => funext fun t => (hd t).unique (hV.1 t) (hW t)⟩

#print axioms hermitian_group
#print axioms finite_pencil
end Detector.General.Variance
