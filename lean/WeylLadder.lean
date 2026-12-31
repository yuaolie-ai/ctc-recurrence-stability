import FockSource
import SegalExpProductLabels

open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
namespace Detector.Boson.Weyl
open Detector.Boson Detector.Shell

open ContinuousLinearMap
variable {T : ℝ} (hT : 0 < T) (g : Coeff Labels)

/-- In the convention D(v) = exp(a†(v) - a(v)), the amplitude is h⁻¹g. -/
def amplitude := -Complex.I • k hT g

theorem amplitude_apply (i : Labels) : amplitude hT g i = (invFreq T i:ℂ) * g i := by
  simp only [amplitude,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,k_apply,← mul_assoc,
    neg_mul,Complex.I_mul_I,neg_neg,one_mul]

theorem D_amplitude (α : ℝ) :
    D ((α:ℂ) • amplitude hT g) = displacement (k hT g) α := by
  rw [D_real,amplitude,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]

theorem square_D (α : ℝ) (x y : F) :
    let U := D ((α:ℂ) • amplitude hT g)
    source T g α x y ↔ K T (U x) (U (y + ((α^2*S T g:ℝ):ℂ) • x)) := by
  rw [D_amplitude]
  exact complete_square hT g α x y

theorem shift_field_graph (x y : F) (α : ℝ) :
    generator g x y ↔ generator g (displacement (k hT g) α x)
      (displacement (k hT g) α (y + ((α * (2*S T g):ℝ):ℂ) • x)) := by
  have he : area g (k hT g) = 2*S T g := by simp [area,k_pairing]
  rw [generator_iff,generator_iff,← he]
  exact translate_iff g (k hT g) x y α

#print axioms amplitude_apply
#print axioms D_amplitude
#print axioms square_D
#print axioms shift_field_graph
end Detector.Boson.Weyl
