import FockControl
import LocalDetector

/-! A contrasting autonomous apparatus on the same detector and Fock
space. A control-dependent energy splitting has a visible effect at
one quarter of a period but every joint input returns at a full turn. -/
noncomputable section
open scoped ComplexInnerProductSpace
namespace Detector.Autonomy.Field
open Detector.FieldCuts Detector.Boson Detector.Boson.Smear Detector.Boson.Graph

def echo (d : Profile) (q : ℕ) (ht : 0 < d.T) :=
  switch (branch d q ht 0) (branch d (q+2) ht 0)

theorem echo_all (d : Profile) (q : ℕ) (ht : 0 < d.T) (x : Joint Sys) :
    (echo d q ht).U d.T x = (-1:ℂ)^q • x := by
  change pair (group d q ht 0 d.T (x false)) (group d (q+2) ht 0 d.T (x true)) = _
  rw [free_group,free_group,freeJoint_closes ht,freeJoint_closes ht,pow_add]
  norm_num
  rw [← pair_scale,pair_split]

def shift (x : Sys) : Sys := pair (Complex.I • x false) ((-Complex.I) • x true)

theorem quarter (d : Profile) (q : ℕ) (ht : 0 < d.T) (x : Sys) :
    (branch d (q+2) ht 0).U (d.T/4) x = (branch d q ht 0).U (d.T/4) (shift x) := by
  change group d (q+2) ht 0 (d.T/4) x = group d q ht 0 (d.T/4) (shift x)
  rw [free_group,free_group]
  let z := (Real.pi : ℂ)*Complex.I*q/d.T * ((d.T/4:ℝ):ℂ)
  have he : (Real.pi : ℂ)*Complex.I*((q+2:ℕ):ℂ)/d.T * ((d.T/4:ℝ):ℂ) =
      z + (Real.pi:ℂ)*Complex.I/2 := by
    have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
    unfold z
    push_cast
    field_simp
    ring
  have hi : Complex.exp ((Real.pi:ℂ)*Complex.I/2) = Complex.I := by
    rw [show (Real.pi:ℂ)*Complex.I/2 = (Real.pi:ℂ)/2*Complex.I by ring]
    exact Complex.exp_pi_div_two_mul_I
  have hn : Complex.exp (-((Real.pi:ℂ)*Complex.I/2)) = -Complex.I := by
    rw [Complex.exp_neg,hi,Complex.inv_I]
  simp only [freeJoint,he,neg_add,Complex.exp_add,hi,hn,shift,fst,snd,map_smul,smul_smul,z]

theorem quarter_readout (d : Profile) (q : ℕ) (ht : 0 < d.T) (x : Sys)
    (hx : x false = x true) :
    ⟪(branch d q ht 0).U (d.T/4) x, (branch d (q+2) ht 0).U (d.T/4) x⟫ = 0 := by
  rw [quarter,LinearIsometryEquiv.inner_map_map,inner_split,shift,fst,snd,
    inner_smul_right,inner_smul_right,hx,neg_mul,add_neg_cancel]

theorem transient (d : Profile) (q : ℕ) (ht : 0 < d.T) (v : F) (hv : ‖v‖ = 1) :
    let a := Pulse.Qubit.psi v
    ‖a‖ = 1 ∧
    ⟪(branch d q ht 0).U (d.T/4) a, (branch d (q+2) ht 0).U (d.T/4) a⟫ = 0 ∧
    ∀ x, Returns (echo d q ht) d.T x := by
  refine ⟨(Pulse.Qubit.witness hv).1,quarter_readout d q ht _ ?_,
    fun x => ⟨_,echo_all d q ht x⟩⟩
  simp [Pulse.Qubit.psi,Resonant.plus]

#print axioms echo_all
#print axioms quarter
#print axioms quarter_readout
#print axioms transient
end Detector.Autonomy.Field
