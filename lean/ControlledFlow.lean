import CompactTime
open Detector.FieldCuts
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Autonomy

structure Flow (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  U : ℝ → H ≃ₗᵢ[ℂ] H
  zero : ∀ x, U 0 x = x
  add : ∀ t s x, U (t+s) x = U t (U s x)
  cont : ∀ x, Continuous (fun t => U t x)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Returns (A : Flow H) (T : ℝ) (x : H) : Prop := ∃ z : ℂ, A.U T x = z • x

theorem pair_equal {x y u v : H} : pair x y = pair u v ↔ x = u ∧ y = v := by
  constructor
  · intro e
    exact ⟨congrArg (fun a : Joint H => a false) e,congrArg (fun a : Joint H => a true) e⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem pair_split (x : Joint H) : pair (x false) (x true) = x := by
  apply PiLp.ext
  intro i
  cases i <;> rfl

theorem pair_scale (c : ℂ) (x y : H) :
    c • pair x y = pair (c • x) (c • y) := by
  apply PiLp.ext
  intro i
  cases i <;> rfl

def controlled (P Q : H ≃ₗᵢ[ℂ] H) : Joint H ≃ₗᵢ[ℂ] Joint H where
  toFun x := pair (P (x false)) (Q (x true))
  invFun x := pair (P.symm (x false)) (Q.symm (x true))
  left_inv x := by simp [pair_split]
  right_inv x := by simp [pair_split]
  map_add' x y := by
    apply PiLp.ext
    intro i
    cases i <;> simp
  map_smul' z x := by
    apply PiLp.ext
    intro i
    cases i <;> simp
  norm_map' x := by
    have he : ‖pair (P (x false)) (Q (x true))‖^2 = ‖x‖^2 := by
      rw [norm_split,norm_split x]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

def switch (A B : Flow H) : Flow (Joint H) where
  U t := controlled (A.U t) (B.U t)
  zero x := by
    change pair (A.U 0 (x false)) (B.U 0 (x true)) = x
    rw [A.zero,B.zero,pair_split]
  add t s x := by
    change pair (A.U (t+s) (x false)) (B.U (t+s) (x true)) =
      pair (A.U t (A.U s (x false))) (B.U t (B.U s (x true)))
    rw [A.add,B.add]
  cont x := FieldCuts.join.continuous.comp ((A.cont (x false)).prodMk (B.cont (x true)))

theorem switch_apply (A B : Flow H) (t : ℝ) (x y : H) :
    (switch A B).U t (pair x y) = pair (A.U t x) (B.U t y) := rfl

theorem common_phase (A B : Flow H) (T : ℝ) (x y : H) :
    Returns (switch A B) T (pair x y) ↔
      ∃ z : ℂ, A.U T x = z • x ∧ B.U T y = z • y := by
  simp only [Returns,switch_apply,pair_scale,pair_equal]

theorem off_return (A B : Flow H) (T : ℝ) (x : H) :
    Returns (switch A B) T (pair x 0) ↔ Returns A T x := by
  rw [common_phase]
  simp [Returns]

theorem on_return (A B : Flow H) (T : ℝ) (x : H) :
    Returns (switch A B) T (pair 0 x) ↔ Returns B T x := by
  rw [common_phase]
  simp [Returns]

theorem excludes_on (A B : Flow H) (T : ℝ) (x : H)
    (h : ¬ Returns B T x) (u v : ℂ) (hv : v ≠ 0) :
    ¬ Returns (switch A B) T (pair (u • x) (v • x)) := by
  rw [common_phase]
  rintro ⟨z,_,hz⟩
  rw [map_smul,smul_comm z v] at hz
  exact h ⟨z,(smul_right_injective H hv) hz⟩

#print axioms switch_apply
#print axioms common_phase
#print axioms off_return
#print axioms on_return
#print axioms excludes_on
end Detector.Autonomy
