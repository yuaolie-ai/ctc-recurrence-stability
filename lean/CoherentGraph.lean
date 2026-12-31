import CoherentSpace
import GraphCore

open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
namespace Detector.Boson.Weyl
open Detector.Boson Detector.Shell

variable {T : ℝ} (hT : 0 < T) {x y : F}

def smallGraph (T : ℝ) : Submodule ℂ (F × F) where
  carrier := {p | p.1 ∈ coherentSpan T ∧ K T p.1 p.2}
  zero_mem' := ⟨(coherentSpan T).zero_mem,fun i => by simp⟩
  add_mem' := fun a b => ⟨(coherentSpan T).add_mem a.1 b.1,a.2.plus b.2⟩
  smul_mem' := fun c _ a => ⟨(coherentSpan T).smul_mem c a.1,a.2.scale c⟩

def closedGraph (T : ℝ) := (smallGraph T).topologicalClosure

theorem closedGraph_sub (h : (x,y) ∈ closedGraph T) : K T x y := by
  obtain ⟨p,hp,ht⟩ := mem_closure_iff_seq_limit.mp
    (show (x,y) ∈ closure (smallGraph T : Set (F × F)) from h)
  exact K.limit (u := fun n => (p n).1) (v := fun n => (p n).2)
    (fun n => (hp n).2) ((continuous_fst.tendsto _).comp ht) ((continuous_snd.tendsto _).comp ht)

include hT in
theorem graph_approx (g : Coeff Labels) {z : F}
    (h : (x,y) ∈ closedGraph T) (hz : generator g x z) :
    ∃ (p : ℕ → F × F) (w : ℕ → F), (∀ n, p n ∈ smallGraph T) ∧
      (∀ n, generator g (p n).1 (w n)) ∧ Tendsto p atTop (𝓝 (x,y)) ∧ Tendsto w atTop (𝓝 z) := by
  obtain ⟨p,hp,ht⟩ := mem_closure_iff_seq_limit.mp
    (show (x,y) ∈ closure (smallGraph T : Set (F × F)) from h)
  have hu (n : ℕ) : K T (p n).1 (p n).2 := (hp n).2
  choose w hw _ using fun n => field_on_domain hT g (hu n)
  refine ⟨p,w,hp,hw,ht,?_⟩
  exact field_graph_limit hT g hu hw (closedGraph_sub h) hz
    ((continuous_fst.tendsto _).comp ht) ((continuous_snd.tendsto _).comp ht)

theorem closedGraph_shift (g : Coeff Labels) (t : ℝ) {z : F}
    (h : (x,y) ∈ closedGraph T) (hz : generator g x z) :
    (displacement (k hT g) t x,
      displacement (k hT g) t (y + (t:ℂ) • z + ((t^2*S T g:ℝ):ℂ) • x)) ∈ closedGraph T := by
  obtain ⟨p,w,hp,hw,ht,hw'⟩ := graph_approx hT g h hz
  have ha : Tendsto (fun n => (p n).1) atTop (𝓝 x) := (continuous_fst.tendsto _).comp ht
  have hb : Tendsto (fun n => (p n).2) atTop (𝓝 y) := (continuous_snd.tendsto _).comp ht
  let U := displacement (k hT g) t
  have hv := (hb.add (hw'.const_smul (t:ℂ))).add (ha.const_smul ((t^2*S T g:ℝ):ℂ))
  apply mem_closure_of_tendsto (((U.continuous.tendsto _).comp ha).prodMk_nhds
    ((U.continuous.tendsto _).comp hv))
  exact Eventually.of_forall fun n =>
    ⟨coherentSpan_shift hT g t (hp n).1,energy_displacement hT g t (hp n).2 (hw n)⟩

#print axioms closedGraph_sub
#print axioms graph_approx
#print axioms closedGraph_shift
end Detector.Boson.Weyl
