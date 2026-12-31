import CompleteSquare

/-! The graph closure of the original number-bounded field sum.
The core carries the free energy domain requirement throughout. -/

open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
namespace Detector.Boson.Weyl
open Detector.Boson Detector.Shell

open Detector.Generator Detector.General.Affine Detector.General.Source
variable {T : ℝ} (hT : 0 < T) (g : Coeff Labels) (α : ℝ)

def bare (T : ℝ) (g : Coeff Labels) (α : ℝ) (x y : F) :=
  Core x ∧ ∃ z, K T x z ∧ y = z + (α:ℂ) • segal g x

def flow (α e : ℝ) :=
  transformed (freeUnitary T) (displacement (k hT g) α) (e - α^2*S T g)

theorem flow_spec (e : ℝ) :
    Autonomous (fun x y => source T g α x (y - (e:ℂ) • x)) (flow hT g α e) :=
  sector_exists (displacement (k hT g)) (free_autonomous T) (complete_square hT g) α e

theorem source_spec : Autonomous (source T g α) (flow hT g α 0) := by
  simpa only [Complex.ofReal_zero,zero_smul,sub_zero] using flow_spec hT g α 0

include hT
theorem source_selfadjoint : AdjGraph (source T g α) :=
  selfadjoint (source_spec hT g α)

theorem source_closed {u v : ℕ → F} {x y : F}
    (h : ∀ n, source T g α (u n) (v n))
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) :
    source T g α x y := by
  apply (complete_square hT g α x y).mpr
  let D := displacement (k hT g) α
  exact K.limit (fun n => (complete_square hT g α _ _).mp (h n))
    ((D.continuous.tendsto _).comp hu)
    ((D.continuous.tendsto _).comp (hv.add (hu.const_smul ((α^2*S T g:ℝ):ℂ))))

theorem closure_iff (x y : F) :
    source T g α x y ↔ (x,y) ∈ closure {p : F × F | bare T g α p.1 p.2} := by
  constructor
  · rintro ⟨z,w,hz,hw,rfl⟩
    obtain ⟨w',hw',ht⟩ := field_on_domain hT g hz
    have he := field_unique hw' hw
    subst w'
    have ht' := (P_limit z).add (ht.const_smul (α:ℂ))
    apply mem_closure_of_tendsto ((P_limit x).prodMk_nhds ht')
    exact Eventually.of_forall fun n =>
      ⟨⟨n,by change P n (P n x) = P n x; rw [p_nested,min_self]⟩,_,P_graph hz n,rfl⟩
  · intro h
    obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp h
    refine source_closed hT g α (u := fun n => (u n).1) (v := fun n => (u n).2) ?_
      ((continuous_fst.tendsto (x,y)).comp ht) ((continuous_snd.tendsto (x,y)).comp ht)
    intro n
    obtain ⟨⟨m,hm⟩,z,hz,he⟩ := hu n
    exact ⟨_,_,hz,generator_core g hm,he⟩

theorem closed_square (x y : F) :
    (x,y) ∈ closure {p : F × F | bare T g α p.1 p.2} ↔
    K T (displacement (k hT g) α x)
      (displacement (k hT g) α (y + ((α^2*S T g:ℝ):ℂ) • x)) :=
  (closure_iff hT g α x y).symm.trans (complete_square hT g α x y)

#print axioms flow_spec
#print axioms source_spec
#print axioms source_selfadjoint
#print axioms source_closed
#print axioms closure_iff
#print axioms closed_square
end Detector.Boson.Weyl
