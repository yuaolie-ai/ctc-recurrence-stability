import LocalBlochFull
import AffineEvolutionDomain
import FockBackground
import ControlledFlow

/-!
# Identification of the longitudinal gate from its Fock-space generator

In the input Fock space the false detector component is the ground
state. The physical spin in FockBackground has eigenvalues (-1,+1),
whereas the Bloch coordinates use (+1,-1). Thus adding c times the
physical spin increases the gap by 2c and gives the gate W(-c T) in
these coordinates. The optimal costs only depend on |sin(c T)|.
-/
noncomputable section
namespace Detector.LocalBloch
open FieldCuts Detector.General Detector.General.Affine Detector.Generator Detector.Instability
open scoped ComplexInnerProductSpace ComplexConjugate
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000

theorem interaction_sector {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {K : H → H → Prop} {U : ℝ → H ≃ₗᵢ[ℂ] H}
    (hU : Autonomous K U) (V : H →L[ℂ] H) (hs : ∀ x y, ⟪x,V y⟫ = ⟪V x,y⟫)
    (hc : ∀ t x, V (U t x) = U t (V x)) (x : H) (r : ℝ)
    (he : V x = (r:ℂ) • x) (T : ℝ) :
    interaction hU V T x = Complex.exp ((-Complex.I * (r:ℂ)) * T) • x := by
  let A := fun t => -Complex.I • rotating U V t
  let z := -Complex.I * (r:ℂ)
  let g := fun t : ℝ => Complex.exp (z * t) • x
  have hr (t : ℝ) : rotating U V t x = (r:ℂ) • x := by
    rw [rotating_apply,hc,LinearIsometryEquiv.symm_apply_apply,he]
  have hg (t : ℝ) : HasDerivAt g (A t (g t)) t := by
    have hid : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 t := by
      simpa using (hasDerivAt_id' t).ofReal_comp
    convert ((hid.const_mul z).cexp.smul_const x) using 1
    simp only [A,g,ContinuousLinearMap.smul_apply,map_smul,hr,smul_smul,mul_one,z]
  have eq := skew_norm_all A (skew V hs U) (fun t => interaction hU V t x - g t)
    (fun t => by rw [map_sub]; exact (interaction_deriv hU V x t).sub (hg t)) T
  have hg0 : g 0 = x := by simp [g]
  rw [interaction_zero,hg0,sub_self,norm_zero,norm_eq_zero,sub_eq_zero] at eq
  exact eq

open Boson Boson.Graph Boson.Smear Detector.Instability.FockBackground Detector.Autonomy

def shiftZ (c : ℝ) : Joint F →L[ℂ] Joint F := (c:ℂ) • spin

theorem shiftZ_symm (c : ℝ) (x y : Joint F) : ⟪x,shiftZ c y⟫ = ⟪shiftZ c x,y⟫ := by
  simp only [shiftZ,ContinuousLinearMap.smul_apply,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,spin_symm]

variable (d : Profile) (q : ℕ) (ht : 0 < d.T) (c : ℝ)

def on := perturbed (group_spec d q ht 0) (shiftZ c) (shiftZ_symm c)

theorem longitudinal_generator :
    Autonomous (fun x y => hamiltonian d q 0 x (y - shiftZ c x)) (on d q ht c) :=
  perturbed_autonomous (group_spec d q ht 0) (shiftZ c) (shiftZ_symm c)

theorem on_unique {V : ℝ → Joint F ≃ₗᵢ[ℂ] Joint F}
    (hv : Autonomous (fun x y => hamiltonian d q 0 x (y - shiftZ c x)) V) :
    V = on d q ht c :=
  unique_group hv (longitudinal_generator d q ht c)

theorem on_formula (t : ℝ) (x : Joint F) :
    on d q ht c t x = group d q ht 0 t
      (pair (phase (c*t) • x false) (conj (phase (c*t)) • x true)) := by
  let a := pair (x false) (0:F)
  let b := pair (0:F) (x true)
  have h0 : x = a+b := by
    apply PiLp.ext; intro i
    cases i <;> simp [a,b]
  have h1 : shiftZ c a = ((-c:ℝ):ℂ) • a := by
    apply PiLp.ext; intro i
    cases i <;> simp [a,shiftZ]
  have h2 : shiftZ c b = (c:ℂ) • b := by
    apply PiLp.ext; intro i
    cases i <;> simp [b,shiftZ]
  have hc (t : ℝ) (y : Joint F) :
      shiftZ c (group d q ht 0 t y) = group d q ht 0 t (shiftZ c y) := by
    simp only [shiftZ,ContinuousLinearMap.smul_apply,spin_free,map_smul]
  have ha := interaction_sector (group_spec d q ht 0) (shiftZ c) (shiftZ_symm c) hc a (-c) h1 t
  have hb := interaction_sector (group_spec d q ht 0) (shiftZ c) (shiftZ_symm c) hc b c h2 t
  have ep : Complex.exp ((-Complex.I * ((-c:ℝ):ℂ)) * t) = phase (c*t) := by
    rw [phase,Complex.ofReal_mul,Complex.ofReal_neg]
    congr 1
    ring
  have em : Complex.exp ((-Complex.I * (c:ℂ)) * t) = conj (phase (c*t)) := by
    rw [phase,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_mul]
    congr 1
    ring
  rw [on,perturbed_apply]
  congr 1
  conv_lhs => rw [h0,map_add,ha,hb,ep,em]
  apply PiLp.ext; intro i
  cases i <;> simp [a,b]

def periodGate := controlled (group d q ht 0 d.T) (on d q ht c d.T)

theorem periodGate_apply (x : J F) :
    periodGate d q ht c x = (-1:ℂ)^q • step (-(c*d.T)) x := by
  have he : phase (-(c*d.T)) = conj (phase (c*d.T)) := by
    rw [phase,phase,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
    congr 1
    ring
  change pair (group d q ht 0 d.T (x false)) (on d q ht c d.T (x true)) =
    (-1:ℂ)^q • W (-(c*d.T)) x
  rw [on_formula,free_group,free_group,freeJoint_closes ht,freeJoint_closes ht,
    W,he,starRingEnd_self_apply]
  simp only [pair_scale]

def channel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : H ≃ₗᵢ[ℂ] H) (R : H →L[ℂ] H) : H →L[ℂ] H :=
  (V : H →L[ℂ] H).comp (R.comp (V.symm : H →L[ℂ] H))

theorem phase_channel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V U : H ≃ₗᵢ[ℂ] H) (r : ℂ) (h : ∀ x, V x = r • U x) (R : H →L[ℂ] H) :
    channel V R = channel U R := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := V.surjective x
  change V (R (V.symm (V y))) = U (R (U.symm (V y)))
  rw [LinearIsometryEquiv.symm_apply_apply,h,h,map_smul,LinearIsometryEquiv.symm_apply_apply,
    map_smul,map_smul]

theorem physical_channel (R : J F →L[ℂ] J F) :
    channel (periodGate d q ht c) R = channel (step (-(c*d.T))) R :=
  phase_channel _ _ _ (periodGate_apply d q ht c) R

open Detector.Return
def Realizable (p k x y z : ℝ) : Prop :=
  ∃ (ι : Type) (ψ : ι → J F) (u v w : ℝ),
    Reads ψ false (1-p) (x-u) (y-v) (z-w) ∧ Reads ψ true p u v w ∧
    NormalState (den ψ) ∧ singularNorm (channel (periodGate d q ht c) (den ψ) - den ψ) / 2 ≤ k

theorem physical_iff {p k x y z : ℝ} :
    Realizable d q ht c p k x y z ↔ CanRead F p (-(c*d.T)) k x y z := by
  simp only [Realizable,physical_channel]
  rfl

theorem physical_capsule {p x y z : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hs : Real.sin (c*d.T) ≠ 0) :
    Realizable d q ht c p 0 x y z ↔ x^2+y^2+(max (|z|-p) 0)^2 ≤ (1-p)^2 := by
  rw [physical_iff]
  exact (geometry Boson.vacuum (by simp [Boson.vacuum,ket_norm]) hp hp'
    (θ := -(c*d.T)) (by simpa using hs)).1

theorem physical_coherence {p k : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hs : Real.sin (c*d.T) ≠ 0) (hk : 0 ≤ k) :
    IsGreatest {r : ℝ | ∃ x y z, Realizable d q ht c p k x y z ∧ r = |x|}
      (1-p + min p (k/|Real.sin (c*d.T)|)) ∧
    IsLeast {r : ℝ | ∃ x y z, Realizable d q ht c p k x y z ∧
      r = singularNorm (qubit 1 0 0 - qubit x y z) / 2}
      (max (p-k/|Real.sin (c*d.T)|) 0 / 2) := by
  simp only [physical_iff]
  simpa only [Real.sin_neg,abs_neg] using
    (coherence Boson.vacuum (by simp [Boson.vacuum,ket_norm]) hp hp'
      (θ := -(c*d.T)) (by simpa using hs) hk)

#print axioms periodGate_apply
#print axioms physical_channel
#print axioms physical_iff
#print axioms physical_capsule
#print axioms physical_coherence

#print axioms interaction_sector
#print axioms longitudinal_generator
#print axioms on_unique
#print axioms on_formula
end Detector.LocalBloch
