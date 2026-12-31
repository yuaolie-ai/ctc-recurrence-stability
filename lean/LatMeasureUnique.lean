import LatticeNecBase
import Mathlib.MeasureTheory.Measure.CharacteristicFunction

/-! Uniqueness of the finite real spectral measure from its diagonal
unitary matrix element. The sign of the characteristic function is
opposite to the convention for the physical time evolution. -/
open MeasureTheory
noncomputable section
namespace Detector.Spectral

theorem wave_measure_unique {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ t : ℝ, (∫ v, wave t v ∂μ) = ∫ v, wave t v ∂ν) : μ = ν := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real,charFun_apply_real]
  simpa only [wave,Complex.ofReal_mul,Complex.ofReal_neg,neg_mul,neg_neg] using h (-t)

#print axioms wave_measure_unique
end Detector.Spectral
