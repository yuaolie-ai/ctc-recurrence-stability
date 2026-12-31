import WeylLadder

/-! The exponential domain over Dom(h). Since h has a strictly positive
gap, every v in this domain can be written uniquely as h⁻¹g. -/

open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
namespace Detector.Boson.Weyl
open Detector.Boson Detector.Shell

variable {T : ℝ} (hT : 0 < T)

def oneDomain (T : ℝ) (u : Coeff Labels) : Prop :=
  ∃ g : Coeff Labels, ∀ i, g i = ((2 * Real.pi * (i.1+1:ℝ) / T:ℝ):ℂ) * u i

theorem oneDomain_iff (u : Coeff Labels) :
    oneDomain T u ↔ ∃ g : Coeff Labels, u = amplitude hT g := by
  have he (i : Labels) :
      ((2 * Real.pi * (i.1+1:ℝ) / T:ℝ):ℂ) * (invFreq T i:ℂ) = 1 := by
    rw [← Complex.ofReal_mul,invFreq,div_mul_div_cancel₀ hT.ne',
      div_self (by positivity),Complex.ofReal_one]
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨g,lp.ext (funext (fun i => ?_))⟩
    rw [amplitude_apply,hg,← mul_assoc,mul_comm (invFreq T i:ℂ),he,one_mul]
  · rintro ⟨g,rfl⟩
    refine ⟨g,fun i => ?_⟩
    rw [amplitude_apply,← mul_assoc,he,one_mul]

def coherentSpan (T : ℝ) := Submodule.span ℂ
  {x : F | ∃ u : Coeff Labels, oneDomain T u ∧ x = D u (ket 0)}

theorem vac_coherent (T : ℝ) : (ket 0 : F) ∈ coherentSpan T :=
  Submodule.subset_span ⟨0,⟨0,fun i => by simp⟩,(D_zero _).symm⟩

theorem coherentSpan_shift (g : Coeff Labels) (t : ℝ) {x : F} (hx : x ∈ coherentSpan T) :
    displacement (k hT g) t x ∈ coherentSpan T := by
  rw [← D_amplitude]
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := (oneDomain_iff hT u).mp hu
    rw [D_projective]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨_,(oneDomain_iff hT _).mpr ⟨(t:ℂ) • g + v,?_⟩,rfl⟩
    apply lp.ext
    funext i
    simp only [lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,
      smul_eq_mul,amplitude_apply]
    ring
  | zero => simp
  | add x y _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul c x _ a => rw [map_smul]; exact Submodule.smul_mem _ _ a

theorem K.plus {T : ℝ} {x y a b : F} (hx : K T x a) (hy : K T y b) :
    K T (x+y) (a+b) := by
  intro i
  change a i + b i = _ * (x i + y i)
  rw [hx i,hy i,mul_add]

include hT in
theorem coherent_energy {x : F} (hx : x ∈ coherentSpan T) : ∃ y, K T x y := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨g,rfl⟩ := (oneDomain_iff hT u).mp hu
    have he := D_amplitude hT g 1
    rw [Complex.ofReal_one,one_smul] at he
    rw [he,domain_invariant]
    exact ⟨_,K_ket T _⟩
  | zero => exact ⟨0,fun i => by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨z,hz⟩ := a
    obtain ⟨w,hw⟩ := b
    exact ⟨_,hz.plus hw⟩
  | smul c _ _ a =>
    obtain ⟨z,hz⟩ := a
    exact ⟨_,hz.scale c⟩

#print axioms oneDomain_iff
#print axioms vac_coherent
#print axioms coherentSpan_shift
#print axioms K.plus
#print axioms coherent_energy
end Detector.Boson.Weyl
