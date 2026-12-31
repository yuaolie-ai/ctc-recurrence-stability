import ScalarCriterion
import RayAnalytic

/-! Parameter-space dichotomy for a strongly continuous family of
unitary endpoints with real-analytic matrix elements on affine lines.
No derivative condition or choice of a reference Hamiltonian is needed.
Line analyticity is an explicit hypothesis, not a conclusion about
general unbounded perturbations. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.General.AnalyticEndpoint

variable {P H : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- If one value is nonzero, zeros are isolated on every line joining
a parameter to this witness. This also covers a constant line. -/
theorem away_from_zeros {f : P → ℂ}
    (ha : ∀ p v, AnalyticOnNhd ℝ (fun t : ℝ => f (p + t • v)) Set.univ)
    {w : P} (hw : f w ≠ 0) (p : P) (s : ℝ) :
    ∀ᶠ t in 𝓝[≠] s, f (p + t • (w - p)) ≠ 0 := by
  let g : ℝ → ℂ := fun t => f (p + t • (w - p))
  have h : AnalyticOnNhd ℝ g Set.univ := ha p (w - p)
  rcases (h s (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with hz | hn
  · have he : g = (fun _ => 0) := h.eq_of_eventuallyEq analyticOnNhd_const hz
    exact (hw (by simpa [g] using congrFun he 1)).elim
  · exact hn

theorem dense_nonzero {f : P → ℂ}
    (ha : ∀ p v, AnalyticOnNhd ℝ (fun t : ℝ => f (p + t • v)) Set.univ)
    {w : P} (hw : f w ≠ 0) :
    Dense {p | f p ≠ 0} := by
  rw [dense_iff_inter_open]
  intro S hS hne
  obtain ⟨p,hp⟩ := hne
  have ht : Tendsto (fun t : ℝ => p + t • (w-p)) (𝓝[≠] (0:ℝ)) (𝓝 p) := by
    have h : Continuous (fun t : ℝ => p + t • (w-p)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := {(0:ℝ)}ᶜ) (h.tendsto 0)
  have hs := ht.eventually (eventually_mem_set.mpr (hS.mem_nhds hp))
  obtain ⟨t,ht',hfail⟩ := (hs.and (away_from_zeros ha hw p 0)).exists
  exact ⟨p + t • (w-p),ht',hfail⟩

variable (U : P → H ≃ₗᵢ[ℂ] H)

def AllReturns (p : P) : Prop := ∃ z : ℂ, ∀ x, U p x = z • x
def RayReturns (a : H) (p : P) : Prop := ∃ z : ℂ, U p a = z • a

omit [NormedSpace ℝ P] in
theorem closed_ray (hc : ∀ x, Continuous (fun p => U p x)) {a : H} (ha : ‖a‖ = 1) :
    IsClosed {p | RayReturns U a p} := by
  have he : {p | RayReturns U a p} =
      {p | U p a = ⟪a,U p a⟫ • a} := by
    ext p
    constructor
    · rintro ⟨z,hz⟩
      change U p a = ⟪a,U p a⟫ • a
      simp [hz,inner_smul_right,inner_self_eq_norm_sq_to_K,ha]
    · exact fun h => ⟨⟪a,U p a⟫,h⟩
  rw [he]
  exact isClosed_eq (hc a) ((continuous_const.inner (hc a)).smul continuous_const)

omit [NormedSpace ℝ P] in
theorem closed_all (hc : ∀ x, Continuous (fun p => U p x)) {a : H} (ha : ‖a‖ = 1) :
    IsClosed {p | AllReturns U p} := by
  have he : {p | AllReturns U p} =
      ⋂ x : H, {p | U p x = ⟪a,U p a⟫ • x} := by
    ext p
    rw [Set.mem_iInter]
    constructor
    · rintro ⟨z,hz⟩ x
      change U p x = ⟪a,U p a⟫ • x
      simp [hz,inner_smul_right,inner_self_eq_norm_sq_to_K,ha]
    · exact fun h => ⟨⟪a,U p a⟫,h⟩
  rw [he]
  exact isClosed_iInter fun x => isClosed_eq (hc x)
    ((continuous_const.inner (hc a)).smul continuous_const)

/-- A *single* preparation witnesses generic failure in the given
parameter norm. Exceptions on lines through w have no finite cluster. -/
theorem instability (hc : ∀ x, Continuous (fun p => U p x))
    (ha : ∀ a b p v, AnalyticOnNhd ℝ (fun t : ℝ => ⟪b,U (p + t • v) a⟫) Set.univ)
    {w : P} (hw : ¬ AllReturns U w) :
    IsOpen {p | ¬ AllReturns U p} ∧ Dense {p | ¬ AllReturns U p} ∧
    ∃ a b : H, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪b,a⟫ = 0 ∧ ⟪b,U w a⟫ ≠ 0 ∧
      IsOpen {p | ¬ RayReturns U a p} ∧ Dense {p | ¬ RayReturns U a p} ∧
      ∀ p : P, ∀ s : ℝ, ∀ᶠ t in 𝓝[≠] s, ¬ RayReturns U a (p + t • (w - p)) := by
  let W : H →L[ℂ] H := ⟨(U w).toLinearEquiv.toLinearMap,(U w).continuous⟩
  obtain ⟨a,b,hx,hy,ho,hn⟩ := (nonscalar_iff W).mp hw
  let f : P → ℂ := fun p => ⟪b,U p a⟫
  have hf : f w ≠ 0 := hn
  have fail (p : P) (h : f p ≠ 0) : ¬ RayReturns U a p := by
    rintro ⟨z,hz⟩
    exact h (by rw [show f p = ⟪b,U p a⟫ from rfl,hz,inner_smul_right,ho,mul_zero])
  have hd : Dense {p | ¬ RayReturns U a p} :=
    (dense_nonzero (ha a b) hf).mono (fun p hp => fail p hp)
  refine ⟨(closed_all U hc hx).isOpen_compl,?_,a,b,hx,hy,ho,hn,
    (closed_ray U hc hx).isOpen_compl,hd,?_⟩
  · have hsub : {p | ¬ RayReturns U a p} ⊆ {p | ¬ AllReturns U p} := by
      intro p hp
      change ¬ RayReturns U a p at hp
      rintro ⟨z,hz⟩
      exact hp ⟨z,hz a⟩
    exact hd.mono hsub
  intro p s
  exact (away_from_zeros (ha a b) hf p s).mono fun _ h => fail _ h

theorem dichotomy (hc : ∀ x, Continuous (fun p => U p x))
    (ha : ∀ a b p v, AnalyticOnNhd ℝ (fun t : ℝ => ⟪b,U (p + t • v) a⟫) Set.univ) :
    (∀ p, AllReturns U p) ∨
    (IsClosed {p | AllReturns U p} ∧ interior {p | AllReturns U p} = ∅ ∧
      ∃ a : H, ‖a‖ = 1 ∧ IsOpen {p | ¬ RayReturns U a p} ∧ Dense {p | ¬ RayReturns U a p}) := by
  by_cases h : ∀ p, AllReturns U p
  · exact Or.inl h
  push_neg at h
  obtain ⟨w,hw⟩ := h
  obtain ⟨_,hd,a,_,hx,_,_,_,hop,hde,_⟩ := instability U hc ha hw
  right
  refine ⟨closed_all U hc hx,?_,a,hx,hop,hde⟩
  exact interior_eq_empty_iff_dense_compl.mpr hd

#print axioms away_from_zeros
#print axioms dense_nonzero
#print axioms closed_ray
#print axioms closed_all
#print axioms instability
#print axioms dichotomy
end Detector.General.AnalyticEndpoint
