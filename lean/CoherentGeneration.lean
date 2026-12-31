import CoherentGraph
import CyclicKets

open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
namespace Detector.Boson.Weyl
open Detector.Boson Detector.Shell

open scoped Classical
variable {T : ℝ} (hT : 0 < T) {x y : F}

theorem graph_deriv {u v : ℝ → F} (hu : HasDerivAt u x 0) (hv : HasDerivAt v y 0)
    (h : ∀ t, (u t,v t) ∈ closedGraph T) : (x,y) ∈ closedGraph T := by
  have hd := hu.prodMk hv
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  apply (show IsClosed (closedGraph T : Set (F × F)) from isClosed_closure).mem_of_tendsto hd
  refine Eventually.of_forall fun t => ?_
  rw [← Complex.coe_smul]
  exact (closedGraph T).smul_mem _ ((closedGraph T).sub_mem (h (0+t)) (h 0))

theorem graph_generation (g : Coeff Labels) {m : ℕ} (hx : P m x = x)
    (h : (x,y) ∈ closedGraph T) :
    ∃ w, (gen (k hT g) x,w) ∈ closedGraph T := by
  have hy := (closedGraph_sub h).preserve hx
  have hz := segal_raise g hx
  have dx := core_deriv (k hT g) hx 0
  rw [disp_zero] at dx
  have dy := core_deriv (k hT g) hy 0
  have dz := core_deriv (k hT g) hz 0
  have da := (hasDerivAt_id' (0:ℝ)).ofReal_comp
  have db := (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (S T g)).ofReal_comp
  refine ⟨_,graph_deriv dx ((dy.add (da.smul dz)).add (db.smul dx)) ?_⟩
  intro t
  have he := closedGraph_shift hT g t h (generator_core g hx)
  simp only [map_add,map_smul] at he
  exact he

theorem single_domain (T : ℝ) (i : Labels) (z : ℂ) :
    oneDomain T (z • (lp.single 2 i (1:ℂ) : Coeff Labels)) := by
  refine ⟨lp.single 2 i (((2 * Real.pi * (i.1+1:ℝ) / T:ℝ):ℂ) * z),fun j => ?_⟩
  by_cases h : j = i
  · subst j
    simp [lp.single_apply_self]
  simp only [lp.single_apply_ne _ _ _ h,lp.coeFn_smul,Pi.smul_apply,smul_zero,mul_zero]

include hT in
theorem coherent_graph_core (hx : K T x y) : (x,y) ∈ closedGraph T := by
  let L := (closedGraph T).map (LinearMap.fst ℂ F F)
  have hL (v : F) : v ∈ L ↔ ∃ w, (v,w) ∈ closedGraph T := by
    constructor
    · rintro ⟨⟨v,w⟩,hw,rfl⟩
      exact ⟨w,hw⟩
    · rintro ⟨w,hw⟩
      exact ⟨(v,w),hw,rfl⟩
  have hv : (ket 0 : F) ∈ L := (hL _).mpr
    ⟨_,subset_closure (show (_,_) ∈ (smallGraph T : Set (F × F)) from
      ⟨vac_coherent T,K_ket T 0⟩)⟩
  have hm (a : Occ Labels) : ket a ∈ L := by
    apply cyclic_kets L hv _ a
    intro b i z hb
    obtain ⟨g,hg⟩ := (oneDomain_iff hT _).mp (single_domain T i z)
    obtain ⟨w,hw⟩ := (hL _).mp hb
    have hfix : P (number b) (ket b) = ket b := by
      apply p_fix.mpr
      intro j hj
      exact ket_other (fun he => by subst j; omega)
    rw [hg,amplitude,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul,hL]
    exact graph_generation hT g hfix hw
  apply ket_graph_dense (closedGraph T) isClosed_closure _ hx
  intro a z hz
  obtain ⟨w,hw⟩ := (hL _).mp (hm a)
  rw [hz.unique (closedGraph_sub hw)]
  exact hw

#print axioms graph_deriv
#print axioms graph_generation
#print axioms single_domain
#print axioms coherent_graph_core
end Detector.Boson.Weyl
