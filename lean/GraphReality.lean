import FreeGraph
import GraphField

/-! The eigenvalue of the coupled free-energy graph is real. Only symmetry
on the actual graph is used, with the interaction obtained by a cutoff limit. -/
open Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section

namespace Detector.Boson.Graph

theorem Vcut_real (d : Profile) (q m : ℕ) (u : Joint F) :
    (⟪u,Vcut d q m u⟫).im = 0 := by
  let D := d.field.particle 1 q
  have h := D.compressed_skew m 0 u
  rw [← inner_conj_symm (D.C m 0 u) u] at h
  have ha := congrArg Complex.re h
  simp only [Complex.add_re,Complex.conj_re,Complex.zero_re] at ha
  change (⟪u,Complex.I • D.C m 0 u⟫).im = 0
  rw [inner_smul_right,Complex.I_mul_im]
  linarith

theorem field_real (d : Profile) (q : ℕ) (u y : Joint F)
    (hV : Tendsto (fun m => Vcut d q m u) atTop (𝓝 y)) :
    (⟪u,y⟫).im = 0 := by
  have hu : Tendsto (innerSL ℂ u) (𝓝 y) (𝓝 (⟪u,y⟫)) :=
    (innerSL ℂ u).continuous.tendsto y
  have he : Tendsto (fun m => (⟪u,Vcut d q m u⟫).im) atTop (𝓝 (⟪u,y⟫).im) :=
    (Complex.continuous_im.tendsto _).comp (hu.comp hV)
  exact tendsto_nhds_unique he (by simp only [Vcut_real]; exact tendsto_const_nhds)

theorem energy_real (d : Profile) (q : ℕ) (ω c : ℝ) (E : ℂ) (x y : Joint F)
    (hn : graphJ q x ≠ 0)
    (hV : Tendsto (fun m => Vcut d q m (graphJ q x)) atTop (𝓝 y))
    (he : (ω:ℂ) • (x - shellP q x) + (c:ℂ) • y = E • graphJ q x) : (E.re : ℂ) = E := by
  have h := congrArg (fun t : Joint F => (⟪graphJ q x,t⟫).im) he
  have hself : ⟪graphJ q x,graphJ q x⟫ = ((‖graphJ q x‖^2:ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
    rfl
  dsimp only at h
  rw [inner_add_right,inner_smul_right,inner_smul_right,inner_smul_right,hself,
    Complex.add_im,Complex.mul_im,Complex.mul_im,Complex.mul_im,
    graphJ_real,field_real d q _ _ hV] at h
  simp only [Complex.ofReal_im,Complex.ofReal_re,zero_mul,mul_zero,add_zero,zero_add] at h
  have him : E.im = 0 :=
    (mul_eq_zero.mp h.symm).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))
  exact Complex.ext (by simp) (by simp [him])

#print axioms Vcut_real
#print axioms field_real
#print axioms energy_real

end Detector.Boson.Graph
end
