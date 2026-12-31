import AutonomousDyson
import DysonInterval

/-! Arbitrary initial and final times, in either time order.
The converse also characterizes the Dyson propagator by its autonomous form. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Boson.Graph
open Detector.Generator

theorem interval_eq (d : Profile) (q : ℕ) (ht : 0 < d.T) (c s t : ℝ)
    {V : Joint F ≃ₗᵢ[ℂ] Joint F} (hV : (d.field.particle c q).IsInterval s t V)
    (x : Joint F) :
    group d q ht 0 t (V x) = group d q ht c (t-s) (group d q ht 0 s x) := by
  let D := d.field.particle c q
  choose W hW using D.dyson_all
  rw [D.interval_unique hV (D.interval hW s t),LinearIsometryEquiv.trans_apply]
  have he := all_vectors d q ht c s (hW s) ((W s).symm x)
  rw [LinearIsometryEquiv.apply_symm_apply] at he
  rw [← he,← (group_spec d q ht c).add,sub_add_cancel,all_vectors d q ht c t (hW t)]

theorem interval_iff (d : Profile) (q : ℕ) (ht : 0 < d.T) (c s t : ℝ)
    (V : Joint F ≃ₗᵢ[ℂ] Joint F) :
    (d.field.particle c q).IsInterval s t V ↔
    ∀ x, V x = group d q ht 0 (-t) (group d q ht c (t-s) (group d q ht 0 s x)) := by
  have h (Y : Joint F ≃ₗᵢ[ℂ] Joint F) (hy : (d.field.particle c q).IsInterval s t Y)
      (x : Joint F) :
      Y x = group d q ht 0 (-t) (group d q ht c (t-s) (group d q ht 0 s x)) := by
    rw [← interval_eq d q ht c s t hy,← (group_spec d q ht 0).add,neg_add_cancel,
      (group_spec d q ht 0).zero]
  refine ⟨h V,fun hv => ?_⟩
  let D := d.field.particle c q
  choose W hW using D.dyson_all
  have hi := D.interval hW s t
  have he : V = (W s).symm.trans (W t) :=
    LinearIsometryEquiv.ext fun x => (hv x).trans (h _ hi x).symm
  exact he.symm ▸ hi

def propagator (d : Profile) (q : ℕ) (ht : 0 < d.T) (c s t : ℝ) :
    Joint F ≃ₗᵢ[ℂ] Joint F :=
  ((group d q ht 0 s).trans (group d q ht c (t-s))).trans (group d q ht 0 (-t))

theorem propagator_spec (d : Profile) (q : ℕ) (ht : 0 < d.T) (c s t : ℝ) :
    (d.field.particle c q).IsInterval s t (propagator d q ht c s t) :=
  (interval_iff d q ht c s t _).mpr (fun _ => rfl)

theorem propagator_unique (d : Profile) (q : ℕ) (ht : 0 < d.T) (c s t : ℝ) :
    ∃! V, (d.field.particle c q).IsInterval s t V :=
  ⟨_,propagator_spec d q ht c s t,fun _ h =>
    (d.field.particle c q).interval_unique h (propagator_spec d q ht c s t)⟩

private theorem strong_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {α : Type*} [TopologicalSpace α] {U : α → H ≃ₗᵢ[ℂ] H}
    (hu : ∀ x, Continuous (fun p => U p x)) {f : α → H} (hf : Continuous f) :
    Continuous (fun p => U p (f p)) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  have h := half_pos hε
  filter_upwards [Metric.tendsto_nhds.mp (hf.tendsto p) _ h,
    Metric.tendsto_nhds.mp ((hu (f p)).tendsto p) _ h] with z hz hz'
  apply lt_of_le_of_lt (dist_triangle _ (U z (f p)) _)
  rw [(U z).isometry.dist_eq]
  exact (add_lt_add hz hz').trans_eq (add_halves ε)

/-- Joint strong continuity in both time arguments. -/
theorem interval_continuous (d : Profile) (q : ℕ) (ht : 0 < d.T) (c : ℝ) (x : Joint F) :
    Continuous (fun p : ℝ × ℝ => propagator d q ht c p.1 p.2 x) := by
  have h₀ := (group_spec d q ht 0).strong
  have h₁ := (group_spec d q ht c).strong
  change Continuous (fun p : ℝ × ℝ => group d q ht 0 (-p.2)
    (group d q ht c (p.2-p.1) (group d q ht 0 p.1 x)))
  exact strong_apply (U := fun p : ℝ × ℝ => group d q ht 0 (-p.2))
    (fun v => (h₀ v).comp continuous_snd.neg)
    (strong_apply (U := fun p : ℝ × ℝ => group d q ht c (p.2-p.1))
      (fun v => (h₁ v).comp (continuous_snd.sub continuous_fst))
      ((h₀ x).comp continuous_fst))

theorem orbit_equation (d : Profile) (q : ℕ) (ht : 0 < d.T) (c : ℝ)
    (x y : Joint F) (h : hamiltonian d q c x y) (t : ℝ) :
    hamiltonian d q c (group d q ht c t x) (group d q ht c t y) ∧
    HasDerivAt (fun r => group d q ht c r x) ((-Complex.I) • group d q ht c t y) t :=
  (group_spec d q ht c).domain h t

#print axioms interval_eq
#print axioms interval_iff
#print axioms propagator_spec
#print axioms propagator_unique
#print axioms interval_continuous
#print axioms orbit_equation
end Detector.Boson.Graph
