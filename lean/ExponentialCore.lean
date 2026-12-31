import CoherentGeneration
import CoherentVacInner

/-! Completion of the square on the exponential domain of the paper,
including equality of the closed graphs and invariance of this core. -/

open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
namespace Detector.Boson.Weyl
open Detector.Boson Detector.Shell

variable {T : ℝ} (hT : 0 < T) (g : Coeff Labels) (α : ℝ)

def exponential (T : ℝ) := Submodule.span ℂ
  {x : F | ∃ u : Coeff Labels, oneDomain T u ∧ x = expVec u}

theorem exponential_eq (T : ℝ) : exponential T = coherentSpan T := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨u,hu,rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u,hu,rfl⟩)
  apply Submodule.span_le.mpr
  rintro x ⟨u,hu,rfl⟩
  have hm : expVec u ∈ exponential T := Submodule.subset_span ⟨u,hu,rfl⟩
  have h := (exponential T).smul_mem (Complex.exp ((‖u‖:ℂ)^2 / 2))⁻¹ hm
  rw [expVec,inv_smul_smul₀ (Complex.exp_ne_zero _)] at h
  exact h

theorem exponential_invariant (x : F) :
    D ((α:ℂ) • amplitude hT g) x ∈ exponential T ↔ x ∈ exponential T := by
  rw [D_amplitude,exponential_eq]
  refine ⟨fun h => ?_,coherentSpan_shift hT g α⟩
  simpa only [inverse,LinearIsometryEquiv.symm_apply_apply] using
    coherentSpan_shift hT g (-α) h

include hT
theorem exponential_free (x y : F) :
    (x,y) ∈ closure {p : F × F | p.1 ∈ exponential T ∧ K T p.1 p.2} ↔ K T x y := by
  rw [exponential_eq]
  exact ⟨closedGraph_sub,coherent_graph_core hT⟩

theorem exponential_dense : Dense (exponential T : Set F) := by
  rw [exponential_eq]
  have hs : {x | ∃ y, K T x y} ⊆ closure (coherentSpan T : Set F) := by
    rintro x ⟨y,hy⟩
    obtain ⟨p,hp,ht⟩ := mem_closure_iff_seq_limit.mp
      (show (x,y) ∈ closure (smallGraph T : Set (F × F)) from coherent_graph_core hT hy)
    apply mem_closure_of_tendsto ((continuous_fst.tendsto _).comp ht)
    exact Eventually.of_forall (fun n => (hp n).1)
  exact fun x => closure_minimal hs isClosed_closure
    (Detector.General.Affine.dense_domain (free_autonomous T) x)

theorem exponential_domain {x : F} (h : x ∈ exponential T) : ∃ y, source T g α x y := by
  rw [source_domain hT]
  rw [exponential_eq] at h
  exact coherent_energy hT h

theorem exponential_source (x y : F) :
    (x,y) ∈ closure {p : F × F | p.1 ∈ exponential T ∧ source T g α p.1 p.2} ↔
      source T g α x y := by
  rw [exponential_eq]
  constructor
  · intro h
    obtain ⟨p,hp,ht⟩ := mem_closure_iff_seq_limit.mp h
    exact source_closed hT g α (u := fun n => (p n).1) (v := fun n => (p n).2)
      (fun n => (hp n).2) ((continuous_fst.tendsto _).comp ht) ((continuous_snd.tendsto _).comp ht)
  · rintro ⟨v,z,hv,hz,rfl⟩
    obtain ⟨p,w,hp,hw,ht,hw'⟩ := graph_approx hT g (coherent_graph_core hT hv) hz
    have ha : Tendsto (fun n => (p n).1) atTop (𝓝 x) := (continuous_fst.tendsto _).comp ht
    have hb : Tendsto (fun n => (p n).2) atTop (𝓝 v) := (continuous_snd.tendsto _).comp ht
    apply mem_closure_of_tendsto (ha.prodMk_nhds (hb.add (hw'.const_smul (α:ℂ))))
    exact Eventually.of_forall (fun n => ⟨(hp n).1,_,_,(hp n).2,hw n,rfl⟩)

theorem exponential_square (x y : F) :
    let U := D ((α:ℂ) • amplitude hT g)
    (x,y) ∈ closure {p : F × F | p.1 ∈ exponential T ∧ source T g α p.1 p.2} ↔
      K T (U x) (U (y + ((α^2*S T g:ℝ):ℂ) • x)) :=
  (exponential_source hT g α x y).trans (square_D hT g α x y)

#print axioms exponential_eq
#print axioms exponential_invariant
#print axioms exponential_free
#print axioms exponential_dense
#print axioms exponential_domain
#print axioms exponential_source
#print axioms exponential_square
end Detector.Boson.Weyl
