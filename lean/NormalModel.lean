import RealModel
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-! The continuous functional calculus gives a faithful representation
on the actual spectrum. Applying the real Riesz representation to each
vector supplies the scalar measures, including for the zero vector. -/
noncomputable section
namespace Detector.Spectral
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def cfcModel (R : H →L[ℂ] H) (hR : IsStarNormal R) : Model (spectrum ℂ R) H :=
  realModel (cfcHom (R := ℂ) hR)

theorem normal_model (R : H →L[ℂ] H) (hR : IsStarNormal R) :
    ∃ M : Model (spectrum ℂ R) H,
      M.ρ ((ContinuousMap.id ℂ).restrict (spectrum ℂ R)) = R ∧ Function.Injective M.ρ :=
  ⟨cfcModel R hR, cfcHom_id (R := ℂ) hR, (cfcHom_isClosedEmbedding (R := ℂ) hR).injective⟩

#print axioms cfcModel
#print axioms normal_model
end Detector.Spectral
