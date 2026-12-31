import WeylModes

open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
namespace Detector.Boson.Weyl
open Detector.Boson Detector.Shell

variable {T : ℝ} {x y : F}

theorem K.scale (h : K T x y) (c : ℂ) : K T (c • x) (c • y) := by
  intro a
  change c * y a = _ * (c * x a)
  rw [h a]
  ring

theorem K.limit {u v : ℕ → F} (hk : ∀ n, K T (u n) (v n))
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) : K T x y := by
  intro a
  let ω := ((2 * Real.pi * (energy a:ℝ) / T:ℝ):ℂ)
  have hc : Continuous (fun w : F => w a) := by
    simp_rw [← ket_inner]
    exact continuous_const.inner continuous_id
  apply tendsto_nhds_unique ((hc.tendsto _).comp hv)
  apply (((hc.tendsto _).comp hu).const_mul ω).congr'
  exact Eventually.of_forall fun n => (hk n a).symm

theorem K.series {u v : ℕ → F} (hk : ∀ n, K T (u n) (v n))
    (hu : HasSum u x) (hv : HasSum v y) : K T x y := by
  intro a
  let ω := ((2 * Real.pi * (energy a:ℝ) / T:ℝ):ℂ)
  have h₁ : HasSum (fun n => u n a) (x a) := by
    simp_rw [← ket_inner]
    exact (innerSL ℂ (ket a)).hasSum hu
  have h₂ : HasSum (fun n => v n a) (y a) := by
    simp_rw [← ket_inner]
    exact (innerSL ℂ (ket a)).hasSum hv
  exact h₂.unique ((h₁.mul_left ω).congr_fun (fun n => hk n a))

#print axioms K.scale
#print axioms K.limit
#print axioms K.series
end Detector.Boson.Weyl
