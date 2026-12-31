import OrbitFlow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! A fixed local chart at each point. Compute the Lie derivative from the
three terms in the coordinate Killing equation. -/
open Filter Topology
noncomputable section
set_option maxHeartbeats 1000000
namespace Detector.Orbit
variable {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Charts
variable (A : ℝ × E → E)
def field (z : E) := fderiv ℝ A (0,z) (1,0)
def spatial (t : ℝ) (v : E) := fderiv ℝ A (t,0) (0,v)
def equation (b : E → MetricForm E) (v w : E) :=
  fderiv ℝ b 0 (field A 0) v w +
    b 0 (fderiv ℝ (field A) 0 v) w + b 0 v (fderiv ℝ (field A) 0 w)

theorem path_deriv (h : ContDiffAt ℝ 2 A (0,0)) :
    HasDerivAt (fun t => A (t,0)) (field A 0) 0 :=
  (h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
    (f := fun t : ℝ => (t,(0:E))) 0 ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:E)))

theorem space_deriv (t : ℝ) (h : DifferentiableAt ℝ A (t,0)) (v : E) :
    fderiv ℝ (fun z => A (t,z)) 0 v = spatial A t v := by
  have hi := (hasFDerivAt_const (𝕜 := ℝ) t (0:E)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (0:E))
  have he := (h.hasFDerivAt.comp (f := fun z : E => (t,z)) 0 hi).fderiv
  change fderiv ℝ (A ∘ (fun z : E => (t,z))) 0 v = _
  rw [he]
  rfl

theorem variational (h : ContDiffAt ℝ 2 A (0,0)) (v : E) :
    HasDerivAt (fun t => spatial A t v) (fderiv ℝ (field A) 0 v) 0 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ A) (0,0) :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have hs := h.isSymmSndFDerivAt (by simp)
  have ht := (hd.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t,(0:E))) 0
    ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:E)))).clm_apply
      (hasDerivAt_const (0:ℝ) ((0:ℝ),v))
  have hi := (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) (0:E)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (0:E))
  have hz := (hd.hasFDerivAt.comp (f := fun z : E => ((0:ℝ),z)) 0 hi).clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) ((1:ℝ),(0:E)) (0:E))
  have he : fderiv ℝ (field A) 0 v = fderiv ℝ (fderiv ℝ A) (0,0) (0,v) (1,0) := by
    simp only [Function.comp_def] at hz
    unfold field
    rw [hz.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.zero_apply,map_zero,zero_add]
    rfl
  rw [he,hs (0,v) (1,0)]
  simpa only [Function.comp_def,spatial,map_zero,add_zero] using ht

theorem three_terms (h : ContDiffAt ℝ 2 A (0,0)) (hz : A (0,0) = 0)
    (hi : ∀ v, spatial A 0 v = v) (b : E → MetricForm E) (hb : DifferentiableAt ℝ b 0)
    (v w : E) :
    HasDerivAt (fun t => b (A (t,0)) (spatial A t v) (spatial A t w))
      (equation A b v w) 0 := by
  have hb' := DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (E := E) (F := MetricForm E) (f := b) (x := (0:E)) hb
  have hb'' : HasFDerivAt (𝕜 := ℝ) b (fderiv ℝ b (0:E)) (A (0,0)) := by
    rw [hz]
    exact hb'
  have hp := hb''.comp_hasDerivAt (l := b) (l' := fderiv ℝ b (0:E)) (f := fun t : ℝ => A (t,0)) 0 (path_deriv A h)
  simpa only [equation,Function.comp_def,hz,hi,ContinuousLinearMap.add_apply] using
    (hp.clm_apply (variational A h v)).clm_apply (variational A h w)
end Charts
end Detector.Orbit

#print axioms Detector.Orbit.Charts.path_deriv
#print axioms Detector.Orbit.Charts.space_deriv
#print axioms Detector.Orbit.Charts.variational
#print axioms Detector.Orbit.Charts.three_terms
