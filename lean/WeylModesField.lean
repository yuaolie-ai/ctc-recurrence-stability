import WeylModes

/-! The displacement direction k = i h⁻¹g and the energy shift
S = ⟪g, h⁻¹g⟫ for an arbitrary square-summable shell vector. -/
open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
namespace Detector.Boson.Weyl

def invFreq (T : ℝ) (i : Shell.Labels) : ℝ := T / (2*Real.pi*(i.1+1:ℝ))

variable {T : ℝ} (hT : 0 < T) (g : Coeff Shell.Labels)

include hT in
theorem invFreq_pos (i : Shell.Labels) : 0 < invFreq T i := by
  unfold invFreq
  positivity

include hT in
theorem invFreq_bound (i : Shell.Labels) : invFreq T i ≤ T / (2*Real.pi) := by
  apply div_le_div_of_nonneg_left hT.le (by positivity)
  exact le_mul_of_one_le_right (by positivity) (by simp)

def k : Coeff Shell.Labels := by
  refine ⟨fun i => Complex.I * (invFreq T i : ℂ) * g i, ?_⟩
  apply memℓp_gen
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    _ ((coeff_square g).summable.mul_left ((T / (2*Real.pi))^2))
  intro i
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (invFreq_pos hT i),mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (invFreq_pos hT i).le
    (invFreq_bound hT i) _) (sq_nonneg _)

theorem k_apply (i : Shell.Labels) : k hT g i = Complex.I * (invFreq T i : ℂ) * g i := rfl

def S (T : ℝ) (g : Coeff Shell.Labels) :=
  ∑' i, invFreq T i * ‖g i‖^2

include hT in
theorem S_sum : HasSum (fun i => invFreq T i * ‖g i‖^2) (S T g) := by
  apply Summable.hasSum
  apply Summable.of_nonneg_of_le
    (fun i => mul_nonneg (invFreq_pos hT i).le (sq_nonneg _))
    _ ((coeff_square g).summable.mul_left (T / (2*Real.pi)))
  intro i
  exact mul_le_mul_of_nonneg_right (invFreq_bound hT i) (sq_nonneg _)

include hT in
theorem S_pos {g : Coeff Shell.Labels} (hg : g ≠ 0) : 0 < S T g := by
  obtain ⟨i,hi⟩ : ∃ i, g i ≠ 0 := by
    by_contra! h
    exact hg (lp.ext (funext h))
  exact lt_of_lt_of_le (mul_pos (invFreq_pos hT i) (sq_pos_of_pos (norm_pos_iff.mpr hi)))
    ((S_sum hT g).summable.le_tsum i (fun j _ => mul_nonneg (invFreq_pos hT j).le (sq_nonneg _)))

theorem k_pairing : ⟪g,k hT g⟫ = Complex.I * (S T g : ℂ) := by
  apply (lp.hasSum_inner (𝕜 := ℂ) g (k hT g)).unique
  apply ((Complex.hasSum_ofReal.mpr (S_sum hT g)).mul_left Complex.I).congr_fun
  intro i
  rw [RCLike.inner_apply,k_apply,Complex.ofReal_mul,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  ring

theorem field_comm {x : F} {m : ℕ} (hx : P m x = x) :
    segal g (segal (k hT g) x) - segal (k hT g) (segal g x) =
      (2 * Complex.I * (S T g:ℂ)) • x := by
  rw [segal_commute _ _ hx,← inner_conj_symm (y := g) (x := k hT g)]
  rw [k_pairing,map_mul,Complex.conj_I,Complex.conj_ofReal]
  congr 1
  ring

#print axioms invFreq_pos
#print axioms invFreq_bound
#print axioms k_apply
#print axioms S_sum
#print axioms S_pos
#print axioms k_pairing
#print axioms field_comm
end Detector.Boson.Weyl
