import WeylModes
import UnitaryGraph
import GraphDynamics

/-! The graph used for the linear field source is the full strong
generator of the free Fock group. Time acts on every occupation
coordinate, with no truncation in energy or angular labels. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
namespace Detector.Boson.Weyl
open Detector.Generator Detector.Boson.Graph

theorem P_graph {T : ℝ} {x y : F} (h : K T x y) (n : ℕ) :
    K T (P n x) (P n y) := by
  intro a
  rw [p_apply,p_apply,h a]
  split <;> simp

theorem K_ket (T : ℝ) (a : Occ Shell.Labels) :
    K T (ket a) (((2*Real.pi * (energy a:ℝ)/T:ℝ):ℂ) • ket a) := by
  intro b
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases hb : b=a
  · rw [hb]
  rw [ket_other hb,mul_zero,mul_zero]

private theorem rot_id (T t : ℝ) (x : F) : rot T 0 0 true t x = free T (-t) x := by
  simp [rot,rotPhase]

theorem free_strong (T : ℝ) (x : F) : Continuous (fun t => freeUnitary T t x) := by
  have h : Continuous (fun t => rot T 0 0 true t x) := by
    apply (rot_unif T 0 0 true x).continuous
    refine Eventually.of_forall fun s => ?_
    simp_rw [rot_single]
    fun_prop
  change Continuous (fun t => free T t x)
  simpa only [Function.comp_def,rot_id,neg_neg] using h.comp (continuous_id.neg : Continuous (fun t : ℝ => -t))

theorem free_deriv {T : ℝ} {x y : F} (h : K T x y) :
    HasDerivAt (fun t => freeUnitary T t x) (-Complex.I • y) 0 := by
  have hc (a : Occ Shell.Labels) : rowSpeed T 0 0 true a * x a = (Complex.I • y) a := by
    change _ = Complex.I * y a
    rw [h a,rowSpeed]
    simp only [if_true,sub_zero,Complex.ofReal_zero]
    push_cast
    ring
  have hd := (rot_deriv T 0 0 true x (Complex.I • y) hc (-(0:ℝ))).scomp 0
    (hasDerivAt_id' (0:ℝ)).neg
  change HasDerivAt (fun t => free T t x) (-Complex.I • y) 0
  simpa only [Function.comp_def,rot_id,neg_zero,neg_neg,free_zero,neg_smul,one_smul] using hd

theorem free_autonomous (T : ℝ) : Autonomous (K T) (freeUnitary T) := by
  refine ⟨free_zero T,fun t r x => (free_add T t r x).symm,free_strong T,fun x y => ⟨free_deriv,?_⟩⟩
  intro h a
  have hw := pairing_zero (free_deriv (K_ket T a)) h
  simp only [LinearIsometryEquiv.inner_map_map] at hw
  have he := hw.unique (hasDerivAt_const (0:ℝ) ⟪ket a,x⟫)
  have hz (v : F) : freeUnitary T 0 v = v := free_zero T v
  rw [hz,hz,inner_smul_left,Complex.conj_ofReal,ket_inner,ket_inner] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left Complex.I_ne_zero)).symm

#print axioms P_graph
#print axioms K_ket
#print axioms free_strong
#print axioms free_deriv
#print axioms free_autonomous
end Detector.Boson.Weyl
