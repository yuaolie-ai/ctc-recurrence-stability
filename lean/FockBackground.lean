import AutonomousDyson
import StructuralInstability

/-! The full compact-time Fock representation supplies a resonant background.
The unperturbed generator is the autonomous physical Hamiltonian at coupling zero.
The general bounded perturbations below need not be smeared field operators. -/
open Filter Topology
open scoped ComplexInnerProductSpace Classical
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1800000
noncomputable section
namespace Detector.Instability.FockBackground
open Boson Boson.Smear Boson.Graph FieldCuts

/-- The physical detector grading, equal to -1 on g and +1 on e. -/
def spin : Joint F →L[ℂ] Joint F := block (-(FieldCuts.read false)) (FieldCuts.read true)

@[simp] theorem spin_g (x : Joint F) : spin x false = -(x false) := rfl
@[simp] theorem spin_e (x : Joint F) : spin x true = x true := rfl

theorem spin_symm (x y : Joint F) : ⟪spin x,y⟫ = ⟪x,spin y⟫ := by
  rw [inner_split,inner_split,spin_g,spin_e,spin_g,spin_e,inner_neg_left,inner_neg_right]

theorem spin_sq (x : Joint F) : spin (spin x) = x := by
  apply PiLp.ext
  intro i
  cases i <;> simp

/-- Excited detector with the field in its vacuum. -/
def excited : Joint F := pair 0 Boson.vacuum

/-- Ground detector with one normalized radial quantum on shell q (q positive). -/
def ground (q : ℕ) : Joint F := pair (mono (radialIndex (q-1))) 0

theorem excited_unit : ‖excited‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_split]
  simp [excited,Boson.vacuum,ket_norm]

theorem ground_unit (q : ℕ) : ‖ground q‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_split]
  simp [ground,mono,ket_norm]

theorem free_ket (T t : ℝ) (a : Occ Shell.Labels) :
    free T t (ket a) = harmonic T (-(energy a : ℤ)) t • ket a := by
  apply lp.ext
  funext b
  rw [free_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases h : b = a
  · rw [h]
  · rw [ket_other h,mul_zero,mul_zero]

theorem free_vac (T t : ℝ) : free T t Boson.vacuum = Boson.vacuum := by
  rw [Boson.vacuum,free_ket]
  simp [energy,harmonic]

theorem shell_energy (q : ℕ) (hq : 0 < q) :
    energy (Finsupp.single (radialIndex (q-1)) 1) = q := by
  unfold energy
  rw [Finsupp.sum_single_index (by simp)]
  simp only [radialIndex,mul_one]
  omega

theorem spin_free (d : Profile) (q : ℕ) (ht : 0 < d.T) (t : ℝ) (x : Joint F) :
    spin (group d q ht 0 t x) = group d q ht 0 t (spin x) := by
  rw [free_group,free_group]
  apply PiLp.ext
  intro i
  cases i <;> simp [freeJoint]

/-- The two phases agree at all times: the one-quantum frequency cancels
the change in spin energy exactly. -/
theorem resonance (d : Profile) (q : ℕ) (ht : 0 < d.T) (hq : 0 < q) (t : ℝ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ group d q ht 0 t excited = z • excited ∧
      group d q ht 0 t (ground q) = z • ground q := by
  let p := (Real.pi : ℂ) * Complex.I * q / d.T * t
  have h : Complex.exp p * harmonic d.T (-(q : ℤ)) t = Complex.exp (-p) := by
    rw [harmonic, ← Complex.exp_add]
    congr 1
    unfold p
    push_cast
    ring
  have ha : group d q ht 0 t excited = Complex.exp (-p) • excited := by
    rw [free_group]
    apply PiLp.ext
    intro i
    cases i <;> simp [freeJoint,excited,free_vac,p]
  refine ⟨Complex.exp (-p),?_,ha,?_⟩
  · have hu := (group d q ht 0 t).norm_map excited
    rw [ha,norm_smul,excited_unit,mul_one] at hu
    exact hu
  rw [free_group]
  apply PiLp.ext
  intro i
  cases i
  · simp only [freeJoint,ground,PiLp.smul_apply,fst,mono,free_ket,shell_energy q hq,smul_smul]
    rw [h]
  · simp [freeJoint,ground]

/-- The untruncated compact-time example, for every period and every
positive integer label of the resonant shell. -/
def model (d : Profile) (q : ℕ) (ht : 0 < d.T) (hq : 0 < q) : Background (Joint F) where
  T := d.T
  hT := ht
  S := spin
  symmS := spin_symm
  square := spin_sq
  a := excited
  b := ground q
  na := excited_unit
  nb := ground_unit q
  up := by
    apply PiLp.ext
    intro i
    cases i <;> simp [excited]
  down := by
    apply PiLp.ext
    intro i
    cases i <;> simp [ground]
  G := group d q ht 0
  init := (group_spec d q ht 0).zero
  law := (group_spec d q ht 0).add
  strong := (group_spec d q ht 0).strong
  longitudinal := spin_free d q ht
  cycle := ⟨(-1 : ℂ)^q, fun x => (free_group d q ht d.T x).trans (freeJoint_closes ht q x)⟩
  resonant := resonance d q ht hq

theorem autonomous (d : Profile) (q : ℕ) (ht : 0 < d.T) (hq : 0 < q) :
    Generator.Autonomous (hamiltonian d q 0) (model d q ht hq).G :=
  group_spec d q ht 0

theorem unstable (d : Profile) (q : ℕ) (ht : 0 < d.T) (hq : 0 < q) :
    let B := model d q ht hq
    B.Returns 0 ∧ AccPt (0 : transverse B.S) (𝓟 {V | ¬B.Returns V}) ∧
    (0 : transverse B.S) ∉ interior {V | B.Returns V} :=
  (model d q ht hq).unstable

#print axioms spin_free
#print axioms resonance
#print axioms model
#print axioms autonomous
#print axioms unstable

/-- The bounded rest interaction inherited from the original detector model
at a finite particle cutoff. The Hilbert space itself is unchanged. -/
def cutoff (d : Profile) (q m : ℕ) : transverse spin :=
  ⟨Vcut d q m, Vcut_symmetric d q m, by
    intro x
    apply PiLp.ext
    intro i
    cases i
    · rw [spin_g, PiLp.neg_apply]
      rfl
    · rw [spin_e, PiLp.neg_apply]
      change Complex.I • (FieldCuts.phase d.T 1 q 0 • d.field.C m 0 (x false)) =
        -(Complex.I • (FieldCuts.phase d.T 1 q 0 • d.field.C m 0 (-(x false))))
      rw [map_neg,smul_neg,smul_neg,neg_neg]⟩

/-- Every cutoff retaining at least one quantum has exactly the same
vacuum-to-shell matrix element, with its complex phase intact. -/
theorem cutoff_mode (d : Profile) (q m : ℕ) (ht : 0 < d.T) (hq : 0 < q) (hm : 0 < m) :
    (model d q ht hq).mode (cutoff d q m) = d.amp q := by
  change ⟪ground q,Vcut d q m excited⟫ = d.amp q
  rw [inner_split,ground,snd,inner_zero_left,add_zero,fst]
  have h0 : Vcut d q m excited false = d.field.C m 0 d.field.vacuum := by
    change Complex.I • (FieldCuts.phase d.T 1 (-(q:ℤ)) 0 • d.field.C m 0 d.field.vacuum) = _
    simp [smul_smul,FieldCuts.phase,harmonic]
  have hp {k : ℕ} {x : F} (hx : d.field.P k x = x) (hl : k ≤ m) : d.field.P m x = x := by
    calc
      _ = d.field.P m (d.field.P k x) := congrArg _ hx.symm
      _ = _ := by rw [d.field.nested,min_eq_right hl,hx]
  rw [h0,d.field.compress,hp d.field.vac0 (Nat.zero_le _),hp (d.field.raise 0 0 _ d.field.vac0) hm]
  change ⟪mono (radialIndex (q-1)),d.B 0 Boson.vacuum⟫ = d.amp q
  rw [d.inner_mode,Profile.z,Nat.sub_add_cancel hq]
  simp [harmonic]

theorem cutoff_failure (d : Profile) (q m : ℕ) (ht : 0 < d.T) (hq : 0 < q)
    (hm : 0 < m) (ha : d.amp q ≠ 0) :
    let B := model d q ht hq
    ∀ᶠ c in 𝓝[≠] (0:ℝ), ¬B.RayReturn (c • cutoff d q m) ∧ ¬B.Returns (c • cutoff d q m) := by
  apply (model d q ht hq).broken_on_ray (cutoff d q m)
  rw [cutoff_mode d q m ht hq hm]
  exact ha

#print axioms cutoff
#print axioms cutoff_mode
#print axioms cutoff_failure
end Detector.Instability.FockBackground
