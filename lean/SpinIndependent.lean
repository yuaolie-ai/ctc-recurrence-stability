import LongitudinalControl
import ConditionalPhase

/-! Diagonal witnesses for the general theorem. Neither the energies of
the two rays nor the detector grading has to be the same. -/
open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.General.Family
variable {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup P] [NormedSpace ℝ P] (B : Family H P)

theorem diagonal (x : H) (p : P)
    (hx : ∀ t, ∃ z : ℂ, ‖z‖ = 1 ∧ B.G t x = z • x) :
    ⟪x,B.K p x⟫ = (B.T:ℂ) * ⟪x,B.J p x⟫ := by
  have he (t : ℝ) : ⟪x,rotating B.G (B.J p) t x⟫ = ⟪x,B.J p x⟫ := by
    obtain ⟨z,hz,h⟩ := hx t
    rw [rotating_apply, ← (B.G t).inner_map_eq_flip,h,map_smul,inner_smul_left,
      inner_smul_right,← mul_assoc,Complex.conj_mul',hz]
    simp
  have h := (innerSL ℂ x).intervalIntegral_comp_comm
    ((rotating_strong B.G B.hc (B.J p) x).intervalIntegrable (μ := volume) 0 B.T)
  change (∫ t in (0:ℝ)..B.T, ⟪x,rotating B.G (B.J p) t x⟫) =
    ⟪x,(∫ t in (0:ℝ)..B.T, rotating B.G (B.J p) t x)⟫ at h
  simp_rw [he] at h
  rw [K_apply,← h,intervalIntegral.integral_const,sub_zero,← Complex.coe_smul,smul_eq_mul]

theorem different_diagonals (x y : H) (p : P) (nx : ‖x‖ = 1) (ny : ‖y‖ = 1)
    (hx : ∀ t, ∃ z : ℂ, ‖z‖ = 1 ∧ B.G t x = z • x)
    (hy : ∀ t, ∃ z : ℂ, ‖z‖ = 1 ∧ B.G t y = z • y)
    (hne : ⟪x,B.J p x⟫ ≠ ⟪y,B.J p y⟫) :
    ¬ ∃ z : ℂ, ∀ v, B.K p v = z • v := by
  rintro ⟨z,hz⟩
  apply hne
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr B.hT.ne')
  rw [← B.diagonal x p hx,← B.diagonal y p hy,hz,hz]
  simp [inner_smul_right,inner_self_eq_norm_sq_to_K,nx,ny]

theorem diagonal_instability (x y : H) (p : P) (nx : ‖x‖ = 1) (ny : ‖y‖ = 1)
    (hx : ∀ t, ∃ z : ℂ, ‖z‖ = 1 ∧ B.G t x = z • x)
    (hy : ∀ t, ∃ z : ℂ, ‖z‖ = 1 ∧ B.G t y = z • y)
    (hne : ⟪x,B.J p x⟫ ≠ ⟪y,B.J p y⟫) :
    B.Returns 0 ∧ IsOpen {q | ¬ B.Returns q} ∧ Dense {q | ¬ B.Returns q} := by
  have h := general_instability.{_,_,0} B (B.different_diagonals x y p nx ny hx hy hne)
  exact ⟨h.1,h.2.1,h.2.2.1⟩

#print axioms diagonal
#print axioms different_diagonals
#print axioms diagonal_instability
#print axioms general_instability
#print axioms Detector.General.phase_gap_attained
#print axioms Detector.General.fock_no_flip
#print axioms Detector.General.linear_field_phase_gap
end Detector.General.Family
