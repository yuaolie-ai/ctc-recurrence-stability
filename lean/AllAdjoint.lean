import Spectral42

/-! The coupled Hamiltonian is self-adjoint on the original free domain
for every real coupling. Its interaction has finite particle cutoffs that
are bounded and symmetric, and the remainder tends to zero in the operator
norm on graph coordinates. The required cutoff may depend on the coupling. -/
open Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
namespace Detector.Boson.Graph

theorem Vcut_symmetric (d : Profile) (q m : ℕ) (x y : Joint F) :
    ⟪x,Vcut d q m y⟫ = ⟪Vcut d q m x,y⟫ := by
  have h := Vcut_real d q m
  have hp := h (x+y)
  have hi := h (x+Complex.I • y)
  simp only [map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    Complex.conj_I,neg_mul,Complex.add_im,Complex.add_re,Complex.neg_im,Complex.neg_re,
    Complex.I_mul_im,Complex.I_mul_re] at hp hi
  rw [← inner_conj_symm (Vcut d q m x) y]
  apply Complex.ext
  · rw [Complex.conj_re]
    linarith [h x,h y]
  · rw [Complex.conj_im]
    linarith [h x,h y]

private def remainder (d : Profile) (q m : ℕ) : Joint F →L[ℂ] Joint F :=
  fieldOnGraph d q - (Vcut d q m).comp (graphJ q)


private theorem shifted_limit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B V : H →L[ℂ] H) (c : ℝ) (R : ℕ → H →L[ℂ] H) (hR : Tendsto R atTop (𝓝 0)) :
    Tendsto (fun m => A + (c:ℂ) • R m + B) atTop
      (𝓝 (A + ((0:ℝ):ℂ) • V + B)) := by
  have hs := (tendsto_const_nhds (x := (c:ℂ))).smul hR
  rw [smul_zero] at hs
  rw [Complex.ofReal_zero,zero_smul]
  exact (tendsto_const_nhds.add hs).add tendsto_const_nhds

private theorem shifted_tail (d : Profile) (q : ℕ) (ht : 0 < d.T) (c : ℝ)
    (z : ℂ) (hz : z = Complex.I ∨ z = -Complex.I) :
    ∀ᶠ m in atTop, Function.Bijective (shifted q (step d) c (remainder d q m) z) := by
  have h := shifted_bijective q (step_pos ht) (fieldOnGraph d q) z hz
  have hu := ContinuousLinearMap.isUnit_iff_bijective.mpr h.self_of_nhds
  have hN : {x : Joint F →L[ℂ] Joint F | IsUnit x} ∈
      𝓝 (shifted q (step d) 0 (fieldOnGraph d q) z) := Units.isOpen.mem_nhds hu
  have hR : Tendsto (remainder d q) atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := fieldOnGraph d q)).sub (norm_convergence d q)
  have hL : Tendsto (fun m => shifted q (step d) c (remainder d q m) z) atTop
      (𝓝 (shifted q (step d) 0 (fieldOnGraph d q) z)) :=
    shifted_limit ((step d:ℂ) • (ContinuousLinearMap.id ℂ (Joint F) - shellP q))
      (((step d:ℂ)*z) • graphJ q) (fieldOnGraph d q) c (remainder d q) hR
  exact (hL.eventually hN).mono fun _ hh => ContinuousLinearMap.isUnit_iff_bijective.mp hh

private theorem shifted_tail_apply (d : Profile) (q m : ℕ) (c : ℝ)
    (z : ℂ) (x : Joint F) :
    shifted q (step d) c (remainder d q m) z x =
      action q (step d) c (fieldOnGraph d q) x - (c:ℂ) • Vcut d q m (graphJ q x)
        + ((step d:ℂ) * z) • graphJ q x := by
  rw [shifted_apply,action_apply,action_apply,remainder,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply,smul_sub (c:ℂ),add_sub_assoc]

private theorem tail_pairing (d : Profile) (q m : ℕ) (c : ℝ) (u y : Joint F)
    (hu : ∀ v z, coupled q (step d) c (fieldOnGraph d q) v z → ⟪u,z⟫ = ⟪y,v⟫)
    (a : Joint F) :
    ⟪u,shifted q (step d) c (remainder d q m) (-Complex.I) a⟫ =
      ⟪y - (c:ℂ) • Vcut d q m u + ((step d:ℂ)*Complex.I) • u,graphJ q a⟫ := by
  rw [shifted_tail_apply,inner_add_right,inner_sub_right,hu _ _ ⟨a,rfl,rfl⟩,
    inner_smul_right,inner_smul_right,Vcut_symmetric,inner_add_left,inner_sub_left,
    inner_smul_left,inner_smul_left,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_I]

theorem model_selfadjoint_all (d : Profile) (q : ℕ) (ht : 0 < d.T) (c : ℝ) :
    ∀ u y, coupled q (step d) c (fieldOnGraph d q) u y ↔
      ∀ v z, coupled q (step d) c (fieldOnGraph d q) v z → ⟪u,z⟫ = ⟪y,v⟫ := by
  let A := action q (step d) c (fieldOnGraph d q)
  have hs := action_symmetric d q (step d) c (fieldOnGraph d q) (convergence d q)
  intro u y
  constructor
  · rintro ⟨x,rfl,rfl⟩ _ _ ⟨a,rfl,rfl⟩
    exact hs x a
  · intro hu
    obtain ⟨m,hp,hm⟩ := ((shifted_tail d q ht c Complex.I (Or.inl rfl)).and
      (shifted_tail d q ht c (-Complex.I) (Or.inr rfl))).exists
    obtain ⟨x,hx⟩ := hp.2 (y - (c:ℂ) • Vcut d q m u + ((step d:ℂ)*Complex.I) • u)
    rw [shifted_tail_apply] at hx
    have hx' : ∀ v z, coupled q (step d) c (fieldOnGraph d q) v z →
        ⟪graphJ q x,z⟫ = ⟪A x,v⟫ := by
      rintro _ _ ⟨a,rfl,rfl⟩
      exact hs x a
    have he (a : Joint F) :
        ⟪u - graphJ q x,shifted q (step d) c (remainder d q m) (-Complex.I) a⟫ = 0 := by
      rw [inner_sub_left,tail_pairing d q m c u y hu,
        tail_pairing d q m c (graphJ q x) (A x) hx']
      dsimp only [A]
      rw [hx,sub_self]
    obtain ⟨a,ha⟩ := hm.2 (u - graphJ q x)
    have hr := he a
    rw [ha,inner_self_eq_zero,sub_eq_zero] at hr
    refine ⟨x,hr.symm,?_⟩
    rw [hr,add_left_inj,sub_left_inj] at hx
    exact hx

theorem model_closed_all (d : Profile) (q : ℕ) (ht : 0 < d.T) (c : ℝ) :
    IsClosed {p : Joint F × Joint F | coupled q (step d) c (fieldOnGraph d q) p.1 p.2} := by
  have he : {p : Joint F × Joint F | coupled q (step d) c (fieldOnGraph d q) p.1 p.2} =
      ⋂ x : Joint F, {p : Joint F × Joint F |
        ⟪p.1,action q (step d) c (fieldOnGraph d q) x⟫ = ⟪p.2,graphJ q x⟫} := by
    ext p
    simp only [Set.mem_setOf_eq,Set.mem_iInter]
    rw [model_selfadjoint_all d q ht c]
    constructor
    · intro h x
      exact h _ _ ⟨x,rfl,rfl⟩
    · rintro h _ _ ⟨x,rfl,rfl⟩
      exact h x
  rw [he]
  apply isClosed_iInter
  intro x
  exact isClosed_eq (continuous_fst.inner continuous_const) (continuous_snd.inner continuous_const)

#print axioms Vcut_symmetric
#print axioms model_selfadjoint_all
#print axioms model_closed_all
end Detector.Boson.Graph
end
