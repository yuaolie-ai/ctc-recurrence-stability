import GraphReality

/-! Self-adjointness in graph form for the interacting operator.
The free operator is measured from the resonant level and ω is the
fundamental frequency. The domain is the range of graphJ, not a cutoff
space. We prove invertibility at ±iω by openness in the Banach algebra of
bounded graph-coordinate maps. -/
open Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section

namespace Detector.Boson.Graph

def action (q : ℕ) (ω c : ℝ) (V : Joint F →L[ℂ] Joint F) : Joint F →L[ℂ] Joint F :=
  (ω : ℂ) • (ContinuousLinearMap.id ℂ (Joint F) - shellP q) + (c : ℂ) • V

theorem action_apply (q : ℕ) (ω c : ℝ) (V : Joint F →L[ℂ] Joint F) (x : Joint F) :
    action q ω c V x = (ω:ℂ) • (x - shellP q x) + (c:ℂ) • V x := rfl

def coupled (q : ℕ) (ω c : ℝ) (V : Joint F →L[ℂ] Joint F) (u y : Joint F) : Prop :=
  ∃ x, graphJ q x = u ∧ action q ω c V x = y

theorem coupled_domain (q : ℕ) (ω c : ℝ) (V : Joint F →L[ℂ] Joint F) (u : Joint F) :
    (∃ y, coupled q ω c V u y) ↔ ∃ y, Acts q u y := by
  constructor
  · rintro ⟨_,x,rfl,_⟩
    exact ⟨_,acts_graphJ q x⟩
  · rintro ⟨_,hu⟩
    exact ⟨_,_,hu.inverse,rfl⟩

theorem coupled_unique {q : ℕ} {ω c : ℝ} {V : Joint F →L[ℂ] Joint F} {u y z : Joint F}
    (hy : coupled q ω c V u y) (hz : coupled q ω c V u z) : y = z := by
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨w,hw,rfl⟩ := hz
  rw [graphJ_injective q (hx.trans hw.symm)]

theorem field_symmetric (d : Profile) (q : ℕ) (V : Joint F →L[ℂ] Joint F)
    (hV : ∀ x, Tendsto (fun m => Vcut d q m (graphJ q x)) atTop (𝓝 (V x))) (x y : Joint F) :
    ⟪graphJ q x,V y⟫ = ⟪V x,graphJ q y⟫ := by
  have h (z : Joint F) : (⟪graphJ q z,V z⟫).im = 0 := field_real d q _ _ (hV z)
  have hp := h (x+y)
  have hi := h (x+Complex.I • y)
  simp only [map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    Complex.conj_I,neg_mul,Complex.add_im,Complex.add_re,Complex.neg_im,Complex.neg_re,Complex.I_mul_im,Complex.I_mul_re] at hp hi
  rw [← inner_conj_symm (V x) (graphJ q y)]
  apply Complex.ext
  · rw [Complex.conj_re]
    linarith [h x,h y]
  · rw [Complex.conj_im]
    linarith [h x,h y]

theorem action_symmetric (d : Profile) (q : ℕ) (ω c : ℝ) (V : Joint F →L[ℂ] Joint F)
    (hV : ∀ x, Tendsto (fun m => Vcut d q m (graphJ q x)) atTop (𝓝 (V x))) (x y : Joint F) :
    ⟪graphJ q x,action q ω c V y⟫ = ⟪action q ω c V x,graphJ q y⟫ := by
  rw [action_apply,action_apply,inner_add_left,inner_add_right,inner_smul_left,inner_smul_left,
    inner_smul_right,inner_smul_right,Complex.conj_ofReal,Complex.conj_ofReal,
    (acts_graphJ q x).symmetric (acts_graphJ q y),field_symmetric d q V hV]

/-- The free graph-coordinate multiplier for D + z where z is ±i. -/
private def tilt (z : ℂ) (n : ℤ) : ℂ := if n = 0 then z else 1 + z * (n : ℂ)⁻¹

private theorem tilt_norm (z : ℂ) (hz : z = Complex.I ∨ z = -Complex.I) (n : ℤ) :
    1 ≤ ‖tilt z n‖ := by
  unfold tilt
  split
  · rcases hz with rfl|rfl <;> simp
  · apply le_trans _ (Complex.re_le_norm _)
    rw [← Complex.ofReal_intCast,← Complex.ofReal_inv]
    rcases hz with rfl|rfl <;> simp [Complex.mul_re]

def shifted (q : ℕ) (ω c : ℝ) (V : Joint F →L[ℂ] Joint F) (z : ℂ) :
    Joint F →L[ℂ] Joint F := action q ω c V + ((ω:ℂ)*z) • graphJ q

theorem shifted_apply (q : ℕ) (ω c : ℝ) (V : Joint F →L[ℂ] Joint F) (z : ℂ) (x : Joint F) :
    shifted q ω c V z x = action q ω c V x + ((ω:ℂ)*z) • graphJ q x := rfl

private theorem shifted_zero_apply (q : ℕ) (ω : ℝ) (V : Joint F →L[ℂ] Joint F) (z : ℂ)
    (x : Joint F) (i : Bool) (a : Occ Shell.Labels) :
    shifted q ω 0 V z x i a = ((ω:ℂ) * tilt z (detune q i a)) * x i a := by
  rw [shifted_apply,action_apply,Complex.ofReal_zero,zero_smul,add_zero]
  change (ω:ℂ) * (x i a - shellP q x i a) + ((ω:ℂ)*z)*graphJ q x i a = _
  rw [shellP_apply,graphJ_apply,tilt]
  split <;> ring

theorem shifted_bijective (q : ℕ) {ω : ℝ} (hw : 0 < ω) (V : Joint F →L[ℂ] Joint F)
    (z : ℂ) (hz : z = Complex.I ∨ z = -Complex.I) :
    ∀ᶠ c in 𝓝 (0:ℝ), Function.Bijective (shifted q ω c V z) := by
  have ht (n : ℤ) : tilt z n ≠ 0 :=
    norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le zero_lt_one (tilt_norm z hz n)))
  have hw' : (ω:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  have hb : Function.Bijective (shifted q ω 0 V z) := by
    constructor
    · intro x y h
      apply PiLp.ext
      intro i
      apply lp.ext
      funext a
      have he := congrArg (fun t : Joint F => t i a) h
      dsimp only at he
      rw [shifted_zero_apply,shifted_zero_apply] at he
      exact mul_left_cancel₀ (mul_ne_zero hw' (ht _)) he
    · intro y
      have h (i : Bool) (a : Occ Shell.Labels) : ‖(tilt z (detune q i a))⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ (tilt_norm z hz _)
      refine ⟨diagonal _ h ((ω:ℂ)⁻¹ • y),?_⟩
      apply PiLp.ext
      intro i
      apply lp.ext
      funext a
      rw [shifted_zero_apply,diagonal_apply]
      change _ * (_ * ((ω:ℂ)⁻¹ * y i a)) = _
      rw [mul_assoc,mul_inv_cancel_left₀ (ht _),mul_inv_cancel_left₀ hw']
  have hc : Continuous (fun c : ℝ => shifted q ω c V z) := by
    unfold shifted action
    exact (continuous_const.add (Complex.continuous_ofReal.smul continuous_const)).add
      continuous_const
  have hU := (ContinuousLinearMap.isUnit_iff_bijective.mpr hb)
  have hN : {x : Joint F →L[ℂ] Joint F | IsUnit x} ∈ 𝓝 (shifted q ω 0 V z) :=
    Units.isOpen.mem_nhds hU
  exact ((hc.tendsto 0).eventually hN).mono fun _ hh =>
    ContinuousLinearMap.isUnit_iff_bijective.mp hh

/-- The graph is its adjoint graph (no implicit extension of the domain).
The range conditions are established for all sufficiently small real c. -/
theorem graph_selfadjoint (d : Profile) (q : ℕ) {ω : ℝ} (hw : 0 < ω)
    (V : Joint F →L[ℂ] Joint F)
    (hV : ∀ x, Tendsto (fun m => Vcut d q m (graphJ q x)) atTop (𝓝 (V x))) :
    ∀ᶠ c in 𝓝 (0:ℝ), ∀ u y, coupled q ω c V u y ↔
      ∀ v z, coupled q ω c V v z → ⟪u,z⟫ = ⟪y,v⟫ := by
  filter_upwards [shifted_bijective q hw V Complex.I (Or.inl rfl),
    shifted_bijective q hw V (-Complex.I) (Or.inr rfl)] with c hp hm
  intro u y
  have hs := action_symmetric d q ω c V hV
  constructor
  · rintro ⟨x,rfl,rfl⟩ _ _ ⟨a,rfl,rfl⟩
    exact hs x a
  · intro hu
    let w := (ω:ℂ) * Complex.I
    obtain ⟨x,hx⟩ := hp.2 (y+w • u)
    rw [shifted_apply] at hx
    have hy : y - action q ω c V x = -w • (u-graphJ q x) := by
      rw [neg_smul,smul_sub]
      change action q ω c V x + w • graphJ q x = _ at hx
      calc
        _ = (y+w • u) - action q ω c V x - w • u := by abel
        _ = _ := by rw [← hx]; abel
    have ho (a : Joint F) : ⟪u-graphJ q x, shifted q ω c V (-Complex.I) a⟫ = 0 := by
      have h : ⟪u-graphJ q x,action q ω c V a⟫ = ⟪y-action q ω c V x,graphJ q a⟫ := by
        rw [inner_sub_left,inner_sub_left,hs,hu _ _ ⟨a,rfl,rfl⟩]
      rw [shifted_apply,inner_add_right,h,hy,inner_smul_left,inner_smul_right]
      simp only [w,map_neg,map_mul,Complex.conj_ofReal,Complex.conj_I]
      ring
    obtain ⟨a,ha⟩ := hm.2 (u-graphJ q x)
    have hh := ho a
    rw [ha,inner_self_eq_zero,sub_eq_zero] at hh
    refine ⟨x,hh.symm,?_⟩
    rw [hh,sub_self,smul_zero,sub_eq_zero] at hy
    exact hy.symm

theorem graphJ_symmetric (q : ℕ) (x y : Joint F) :
    ⟪graphJ q x,y⟫ = ⟪x,graphJ q y⟫ := by
  have he (a : Joint F) : shellP q (graphJ q a) = shellP q a := by
    rw [graphJ,ContinuousLinearMap.add_apply,map_add,shellP_idem,shellP_invD,add_zero]
  have h := (acts_graphJ q x).symmetric (acts_graphJ q y)
  rw [inner_sub_right,inner_sub_left,shellP_symmetric q (graphJ q x) y,
    ← shellP_symmetric q x (graphJ q y),he,he,shellP_symmetric,sub_left_inj] at h
  exact h

theorem graphJ_dense (q : ℕ) : DenseRange (graphJ q) := by
  let K := LinearMap.range (graphJ q)
  change Dense (K : Set (Joint F))
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  apply eq_bot_iff.mpr
  intro y hy
  have h := (Submodule.mem_orthogonal K y).mp hy (graphJ q (graphJ q y))
    (LinearMap.mem_range.mpr ⟨_,rfl⟩)
  rw [graphJ_symmetric,inner_self_eq_zero] at h
  have hy0 : y = 0 := graphJ_injective q (h.trans (map_zero _).symm)
  rw [hy0]
  exact Submodule.zero_mem _

theorem coupled_closed (d : Profile) (q : ℕ) {ω : ℝ} (hw : 0 < ω)
    (V : Joint F →L[ℂ] Joint F)
    (hV : ∀ x, Tendsto (fun m => Vcut d q m (graphJ q x)) atTop (𝓝 (V x))) :
    ∀ᶠ c in 𝓝 (0:ℝ), IsClosed {p : Joint F × Joint F | coupled q ω c V p.1 p.2} := by
  filter_upwards [graph_selfadjoint d q hw V hV] with c hc
  have he : {p : Joint F × Joint F | coupled q ω c V p.1 p.2} =
      ⋂ x : Joint F, {p : Joint F × Joint F | ⟪p.1,action q ω c V x⟫ = ⟪p.2,graphJ q x⟫} := by
    ext p
    simp only [Set.mem_setOf_eq,Set.mem_iInter]
    rw [hc]
    constructor
    · intro h x
      exact h _ _ ⟨x,rfl,rfl⟩
    · rintro h _ _ ⟨x,rfl,rfl⟩
      exact h x
  rw [he]
  apply isClosed_iInter
  intro x
  exact isClosed_eq (continuous_fst.inner continuous_const) (continuous_snd.inner continuous_const)

#print axioms graphJ_symmetric
#print axioms graphJ_dense
#print axioms coupled_closed
#print axioms coupled_domain
#print axioms coupled_unique
#print axioms field_symmetric
#print axioms action_symmetric
#print axioms shifted_bijective
#print axioms graph_selfadjoint
end Detector.Boson.Graph
end
