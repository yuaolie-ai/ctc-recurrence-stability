import OrbitKilling
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
/-! Pointwise construction of the torsion-free metric coefficients from
the first jet of a nondegenerate symmetric metric. No connection is assumed. -/
open Filter Topology
noncomputable section
set_option maxHeartbeats 1000000
namespace Detector.Orbit
variable {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Charts

def flat (b : MetricForm E) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ where
  toFun v := (b v).toLinearMap
  map_add' v w := by ext; simp
  map_smul' a v := by ext; simp

theorem raise_index [FiniteDimensional ℝ E] (b : MetricForm E)
    (hn : ∀ v, (∀ w, b v w = 0) → v = 0) : Function.Bijective (flat b) := by
  have hi : Function.Injective (flat b) := by
    intro v w h
    apply sub_eq_zero.mp
    apply hn
    intro u
    rw [map_sub,ContinuousLinearMap.sub_apply,sub_eq_zero]
    exact DFunLike.congr_fun h u
  have he : Module.finrank ℝ E = Module.finrank ℝ (E →ₗ[ℝ] ℝ) := by
    rw [Module.finrank_linearMap,Module.finrank_self,mul_one]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi⟩

def lower (D : E →L[ℝ] MetricForm E) (u v : E) : E →ₗ[ℝ] ℝ where
  toFun w := (D u v w + D v u w - D w u v)/2
  map_add' a b := by simp only [map_add,ContinuousLinearMap.add_apply]; ring
  map_smul' a b := by simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,
      RingHom.id_apply]; ring

theorem metric_jet (b : E → MetricForm E) (hd : DifferentiableAt ℝ b 0)
    (hs : ∀ z v w, b z v w = b z w v) (u v w : E) :
    fderiv ℝ b 0 u v w = fderiv ℝ b 0 u w v := by
  have h := DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (E := E) (F := MetricForm E)
    (f := b) (x := (0:E)) hd
  have line : HasDerivAt (fun t : ℝ => t • u) u 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const u
  have hb : HasFDerivAt (𝕜 := ℝ) b (fderiv ℝ b (0:E)) ((0:ℝ) • u) := by
    simpa only [zero_smul] using h
  have hp := hb.comp_hasDerivAt (f := fun t : ℝ => t • u) (l := b)
    (l' := fderiv ℝ b (0:E)) 0 line
  have hv (r s : E) : HasDerivAt (fun t : ℝ => b (t • u) r s) (fderiv ℝ b 0 u r s) 0 := by
    simpa only [Function.comp_def,map_zero,add_zero] using
      (hp.clm_apply (hasDerivAt_const (0:ℝ) r)).clm_apply (hasDerivAt_const (0:ℝ) s)
  have he : (fun t : ℝ => b (t • u) v w) = (fun t : ℝ => b (t • u) w v) :=
    funext fun _ => hs _ _ _
  exact (show HasDerivAt (fun t : ℝ => b (t • u) w v) (fderiv ℝ b 0 u v w) 0 by
    rw [← he]; exact hv v w).unique (hv w v)

/-- The Christoffel map is characterized by metric compatibility and symmetry.
The proof also establishes uniqueness at the chosen chart center. -/
theorem coefficients [FiniteDimensional ℝ E] (b : MetricForm E)
    (hs : ∀ v w, b v w = b w v) (hn : ∀ v, (∀ w, b v w = 0) → v = 0)
    (D : E →L[ℝ] MetricForm E) (hD : ∀ u v w, D u v w = D u w v) :
    ∃! Γ : E → E → E, (∀ u v, Γ u v = Γ v u) ∧
      (∀ u v w, D u v w = b (Γ u v) w + b v (Γ u w)) := by
  let inv := LinearEquiv.ofBijective (flat b) (raise_index b hn)
  let Γ := fun u v => inv.symm (lower D u v)
  have hu (u v w : E) : b (Γ u v) w = (D u v w + D v u w - D w u v)/2 :=
    DFunLike.congr_fun (inv.apply_symm_apply (lower D u v)) w
  refine ⟨Γ,⟨?_,?_⟩,?_⟩
  · intro u v
    apply (raise_index b hn).1
    ext w
    change b (Γ u v) w = b (Γ v u) w
    rw [hu,hu,hD w u v]; ring
  · intro u v w
    rw [hs v (Γ u w),hu,hu,hD u w v]; ring
  · rintro A ⟨ha,hb⟩
    funext u v
    apply (raise_index b hn).1
    ext w
    change b (A u v) w = b (Γ u v) w
    rw [hu,hb,hb,hb,ha v u,ha w u,ha w v,hs v (A u w),hs u (A v w)]
    ring

end Charts
namespace Flow
open Charts
variable (F : Flow M E) (g : M → MetricForm E)
theorem connection [FiniteDimensional ℝ E] (hs : ∀ x v w, g x v w = g x w v)
    (hn : ∀ x v, (∀ w, g x v w = 0) → v = 0) (x : M) (h : F.SmoothAt g x) :
    ∃! Γ : E → E → E, (∀ u v, Γ u v = Γ v u) ∧
      (∀ u v w, fderiv ℝ (F.metric g x) 0 u v w =
        g x (Γ u v) w + g x v (Γ u w)) := by
  apply coefficients _ (hs x) (hn x)
  apply metric_jet _ h.tensor
  intro z v w
  simp only [metric,ContinuousLinearMap.bilinearComp_apply]
  exact hs _ _ _
end Flow
end Detector.Orbit

#print axioms Detector.Orbit.Charts.raise_index
#print axioms Detector.Orbit.Charts.metric_jet
#print axioms Detector.Orbit.Charts.coefficients
#print axioms Detector.Orbit.Flow.connection
