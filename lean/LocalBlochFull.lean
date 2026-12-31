import LocalBlochLift
import LocalBlochTrace
import LocalBlochQubit

/-! Closed statements using the singular-value trace norm both for the
joint residual and for the local detector preparation cost. -/
noncomputable section
namespace Detector.LocalBloch
open Detector.Return
set_option maxHeartbeats 1400000
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {p θ k x y z : ℝ}

def CanRead (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (p θ k x y z : ℝ) : Prop :=
  ∃ (ι : Type) (ψ : ι → J F) (u v w : ℝ),
    Reads ψ false (1-p) (x-u) (y-v) (z-w) ∧ Reads ψ true p u v w ∧
    NormalState (den ψ) ∧
    singularNorm ((step (F := F) θ : J F →L[ℂ] J F).comp
      ((den ψ).comp ((step (F := F) θ).symm : J F →L[ℂ] J F)) - den ψ) / 2 ≤ k

theorem canRead_iff : CanRead F p θ k x y z ↔ Attainable F p θ k x y z := by
  constructor
  · rintro ⟨ι,ψ,u,v,w,h₀,h₁,_,hr⟩
    exact ⟨ι,ψ,u,v,w,h₀,h₁,(within_iff (total h₀ h₁)).mpr hr⟩
  · rintro ⟨ι,ψ,u,v,w,h₀,h₁,hr⟩
    exact ⟨ι,ψ,u,v,w,h₀,h₁,den_normal (total h₀ h₁),(within_iff (total h₀ h₁)).mp hr⟩

theorem geometry (f : F) (hf : ‖f‖ = 1) (hp : 0 ≤ p) (hp' : p ≤ 1) (hs : Real.sin θ ≠ 0) :
    (CanRead F p θ 0 x y z ↔ x^2+y^2+(max (|z|-p) 0)^2 ≤ (1-p)^2) ∧
    ∀ a b c, IsLeast {d : ℝ | ∃ x y z, CanRead F p θ 0 x y z ∧
      d = singularNorm (qubit a b c - qubit x y z) / 2}
      (max (L a b (max (|c|-p) 0) - (1-p)) 0 / 2) := by
  simp only [canRead_iff,qubit_distance]
  exact ⟨joint_capsule f hf hp hp' hs,joint_local_cost f hf hp hp' hs⟩

theorem coherence (f : F) (hf : ‖f‖ = 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hs : Real.sin θ ≠ 0) (hk : 0 ≤ k) :
    IsGreatest {r : ℝ | ∃ x y z, CanRead F p θ k x y z ∧ r = |x|}
      (1-p + min p (k/|Real.sin θ|)) ∧
    IsLeast {d : ℝ | ∃ x y z, CanRead F p θ k x y z ∧
      d = singularNorm (qubit 1 0 0 - qubit x y z) / 2}
      (max (p-k/|Real.sin θ|) 0 / 2) := by
  simp only [canRead_iff,qubit_distance]
  exact joint_finite_optima f hf hp hp' hs hk

#print axioms canRead_iff
#print axioms geometry
#print axioms coherence
end Detector.LocalBloch
