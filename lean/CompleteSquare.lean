import WeylEnergy
import WeylModesFree
import SegalExpGroup
import SourceGraphField
import SourcePhase

/-! An independently defined Hamiltonian sum on the *full* free domain.
The Segal operator is the generator of its own unitary group. A limiting
argument identifies its value on that domain from number projections. -/

open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
namespace Detector.Boson.Weyl
open Detector.Boson Detector.Shell

open Detector.Generator Detector.General.Affine
variable {T : ℝ} {x y w : F}

/-- The graph of H_F + α Φ(g). Neither k, S, nor the displacement occurs here. -/
def source (T : ℝ) (g : Coeff Labels) (α : ℝ) (x y : F) : Prop :=
  ∃ z w, K T x z ∧ generator g x w ∧ y = z + (α:ℂ) • w

theorem field_closed (g : Coeff Labels) {u v : ℕ → F}
    (h : ∀ n, generator g (u n) (v n))
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) :
    generator g x y := by
  apply (selfadjoint (autonomous g) x y).mpr
  intro a b hab
  have he (n : ℕ) := symmetric_graph (autonomous g) (h n) hab
  exact tendsto_nhds_unique
    ((hu.inner tendsto_const_nhds).congr' (Eventually.of_forall he))
    (hv.inner tendsto_const_nhds)

theorem field_unique {g : Coeff Labels} (h : generator g x y) (h' : generator g x w) :
    y = w := by
  have he : -Complex.I • y = -Complex.I • w := HasDerivAt.unique h h'
  exact smul_right_injective F (neg_ne_zero.mpr Complex.I_ne_zero) he

theorem field_on_domain (hT : 0 < T) (g : Coeff Labels) (hy : K T x y) :
    ∃ w, generator g x w ∧ Tendsto (fun n => segal g (P n x)) atTop (𝓝 w) := by
  obtain ⟨w,hw⟩ := field_exists hT g x y hy
  refine ⟨w,field_closed g (fun n => generator_core g (m := n) ?_) (P_limit x) hw,hw⟩
  rw [p_nested,min_self]

theorem source_domain (hT : 0 < T) (g : Coeff Labels) (α : ℝ) (x : F) :
    (∃ y, source T g α x y) ↔ ∃ y, K T x y := by
  constructor
  · rintro ⟨_,a,_,ha,_,_⟩
    exact ⟨a,ha⟩
  · rintro ⟨y,hy⟩
    obtain ⟨w,hw,_⟩ := field_on_domain hT g hy
    exact ⟨_,y,w,hy,hw,rfl⟩

theorem canonical (hT : 0 < T) (g : Coeff Labels) :
    Relations T g (k hT g) (S T g) := by
  constructor
  · rintro x y ⟨m,hx⟩ hxy
    have h := (free_comm hT g hx hxy).scale (-Complex.I)
    rw [smul_add,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul] at h
    exact h
  · rintro x ⟨m,hx⟩
    have he := sub_eq_iff_eq_add.mp (field_comm hT g hx)
    rw [gen,field_scale g ⟨m+1,segal_raise _ hx⟩,he,smul_add,smul_smul,gen,add_comm]
    rw [show -Complex.I * (2*Complex.I*(S T g:ℂ)) = 2*(S T g:ℂ) by
      linear_combination -(2*(S T g:ℂ)) * Complex.I_sq]

/-- The energy of a displaced vector exists on all of Dom H_F. -/
theorem energy_displacement (hT : 0 < T) (g : Coeff Labels) (α : ℝ)
    (hy : K T x y) (hw : generator g x w) :
    K T (displacement (k hT g) α x)
      (displacement (k hT g) α (y + (α:ℂ) • w + ((α^2*S T g:ℝ):ℂ) • x)) := by
  obtain ⟨z,hz,ht⟩ := field_on_domain hT g hy
  have he := field_unique hz hw
  subst z
  have step (n : ℕ) := square_core (canonical hT g) α
    (show Core (P n x) from ⟨n,by rw [p_nested,min_self]⟩) (P_graph hy n)
  have ht' := ((P_limit y).add (ht.const_smul (α:ℂ))).add
    ((P_limit x).const_smul ((α^2*S T g:ℝ):ℂ))
  exact K.limit step (((displacement (k hT g) α).continuous.tendsto x).comp (P_limit x))
    (((displacement (k hT g) α).continuous.tendsto _).comp ht')

theorem domain_invariant (hT : 0 < T) (g : Coeff Labels) (α : ℝ) (x : F) :
    (∃ y, K T (displacement (k hT g) α x) y) ↔ ∃ y, K T x y := by
  have f (t : ℝ) (v : F) (h : ∃ y, K T v y) :
      ∃ y, K T (displacement (k hT g) t v) y := by
    obtain ⟨y,hy⟩ := h
    obtain ⟨w,hw,_⟩ := field_on_domain hT g hy
    exact ⟨_,energy_displacement hT g t hy hw⟩
  refine ⟨fun h => ?_,f α x⟩
  simpa only [inverse,LinearIsometryEquiv.symm_apply_apply] using f (-α) _ h

/-- The former graph hypothesis hW, now with no displacement assumptions. -/
theorem complete_square (hT : 0 < T) (g : Coeff Labels) (α : ℝ) (x y : F) :
    source T g α x y ↔ K T (displacement (k hT g) α x)
      (displacement (k hT g) α (y + ((α^2*S T g:ℝ):ℂ) • x)) := by
  constructor
  · rintro ⟨z,w,hz,hw,rfl⟩
    exact energy_displacement hT g α hz hw
  · intro h
    obtain ⟨z,hz⟩ := (domain_invariant hT g α x).mp ⟨_,h⟩
    obtain ⟨w,hw,_⟩ := field_on_domain hT g hz
    have he := h.unique (energy_displacement hT g α hz hw)
    exact ⟨z,w,hz,hw,add_right_cancel ((displacement (k hT g) α).injective he)⟩

#print axioms field_closed
#print axioms field_unique
#print axioms field_on_domain
#print axioms source_domain
#print axioms canonical
#print axioms energy_displacement
#print axioms domain_invariant
#print axioms complete_square
end Detector.Boson.Weyl
