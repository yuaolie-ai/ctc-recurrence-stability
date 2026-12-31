import WeylCCR
import KGQuotient

open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
namespace Detector.Shell
open Detector.Weyl

variable {E : Type} [AddCommGroup E] [Module ℝ E]
def covariance (v : E →ₗ[ℝ] One area) (x y : E) := ⟪v x,v y⟫

def weylPhase (v : E →ₗ[ℝ] One area) : Cocycle E where
  phase := multiplier (covariance v)
  norm x y := by
    rw [multiplier,Complex.norm_exp]
    have he : (covariance v x y).re = (covariance v y x).re := by
      rw [covariance,covariance,← inner_conj_symm (v y) (v x),Complex.conj_re]
    simp [Complex.div_re,he]
  zero x := by simp [multiplier,covariance]
  inv x := by simp [multiplier,covariance,inner_neg_left,inner_neg_right]
  law x y z := by
    simp only [multiplier,covariance,map_add,inner_add_left,inner_add_right,← Complex.exp_add]
    congr 1
    ring


variable {T r : ℝ} {o : ST}

/-- The representation labels are treated as a discrete group in the Weyl norm.
    No norm continuity of t ↦ W(t x) is asserted. -/
def globalCCR (hT : 0 < T) := weylPhase (oneKG hT)
def globalRed (hT : 0 < T) := weylPhase (oneReduced hT)

/-- A realization of the intrinsic KG cocycle. Its value on arbitrary
    representatives is computed below, independently of the period. -/
def localCCR (hT : 0 < T) (o : ST) (r : ℝ) :=
  weylPhase ((oneKG hT).comp (place T o r))

def localRes (hT : 0 < T) (o : ST) (r : ℝ) :=
  weylPhase ((oneKG hT).comp (placeRestricted T o r))

def localRed (hT : 0 < T) (hr : 0 < r) (hs : 2*r < T) (o : ST) :=
  weylPhase ((oneReduced hT).comp (placeReduced hT hr hs o))

theorem phase_kg (hT : 0 < T) (hr : 0 < r) (hs : 2*r < T) (x y : testD o r) :
    (localCCR hT o r).phase (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      multiplier (minkForm o r) x y := local_multiplier hT hr hs x y

theorem phase_restricted (hT : 0 < T) (hr : 0 < r) (hs : 2*r < T) (x y : testD o r) :
    (localRes hT o r).phase (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      multiplier (minkForm o r) x y := local_multiplier hT hr hs x y

theorem phase_reduced (hT : 0 < T) (hr : 0 < r) (hs : 2*r < T) (x y : testD o r) :
    (localRed hT hr hs o).phase (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      multiplier (minkForm o r) x y := local_multiplier hT hr hs x y

theorem independent_kg {S : ℝ} (hS : 0 < S) (hT : 0 < T) (hr : 0 < r)
    (ha : 2*r < S) (hb : 2*r < T) (o : ST) :
    (localCCR hS o r).phase = (localCCR hT o r).phase := by
  funext x y
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective (localIdeal o r) x
  obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective (localIdeal o r) y
  exact (phase_kg hS hr ha a b).trans (phase_kg hT hr hb a b).symm

theorem independent_reduced {S : ℝ} (hS : 0 < S) (hT : 0 < T) (hr : 0 < r)
    (ha : 2*r < S) (hb : 2*r < T) (o : ST) :
    (localRed hS hr ha o).phase = (localRed hT hr hb o).phase := by
  funext x y
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective (coneIdeal o r) x
  obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective (coneIdeal o r) y
  exact (phase_reduced hS hr ha a b).trans (phase_reduced hT hr hb a b).symm

/-- With only the two field-equation quotients, this condition is necessary
    as well as sufficient. No division or simplicity axiom is used. -/
theorem kg_faithful_iff (hT : 0 < T) (o : ST) (r : ℝ) :
    Cocycle.Embeds (localCCR hT o r) (globalCCR hT) (place T o r).toAddMonoidHom ↔
      LocalExact T o r :=
  (Cocycle.embeds_iff _ _ _ (fun _ _ => rfl)).trans (place_iff T o r)

theorem kg_faithful (hT : 0 < T) (hr : 0 < r) (hs : 2*r < T)
    (hd : DiamondDivision o r) :
    Cocycle.Embeds (localCCR hT o r) (globalCCR hT) (place T o r).toAddMonoidHom :=
  (kg_faithful_iff _ _ _).mpr (division_exact hT hr hs hd)

theorem restricted_faithful (hT : 0 < T) (o : ST) (r : ℝ) :
    Cocycle.Embeds (localRes hT o r) (globalCCR hT) (placeRestricted T o r).toAddMonoidHom :=
  (Cocycle.embeds_iff _ _ _ (fun _ _ => rfl)).mpr (restricted_injective _ _ _)

theorem reduced_faithful (hT : 0 < T) (hr : 0 < r) (hs : 2*r < T) (o : ST) :
    Cocycle.Embeds (localRed hT hr hs o) (globalRed hT)
      (placeReduced hT hr hs o).toAddMonoidHom :=
  (Cocycle.embeds_iff _ _ _ (fun _ _ => rfl)).mpr (reduced_injective hT hr hs o)

#print axioms weylPhase
#print axioms phase_kg
#print axioms phase_restricted
#print axioms phase_reduced
#print axioms independent_kg
#print axioms independent_reduced
#print axioms kg_faithful_iff
#print axioms kg_faithful
#print axioms restricted_faithful
#print axioms reduced_faithful


/-- Mapping from the literal local equation quotient into the reduced global
    algebra needs the full support-preserving division statement, exactly. -/
def kgToRed (hT : 0 < T) (o : ST) (r : ℝ) : LocalKG o r →ₗ[ℝ] ReducedGlobal hT :=
  (localIdeal o r).liftQ (toReduced hT o r)
    ((local_ideal_le T o r).trans (LinearMap.ker_le_ker_comp _ _))

theorem kg_to_reduced_iff (hT : 0 < T) (hr : 0 < r) (hs : 2*r < T) (o : ST) :
    Cocycle.Embeds (localCCR hT o r) (globalRed hT) (kgToRed hT o r).toAddMonoidHom ↔
      DiamondDivision o r := by
  have hm : ∀ x y, (globalRed hT).phase (kgToRed hT o r x) (kgToRed hT o r y) =
      (localCCR hT o r).phase x y := by
    intro x y
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective (localIdeal o r) x
    obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective (localIdeal o r) y
    rfl
  refine (Cocycle.embeds_iff _ _ _ hm).trans ?_
  change Function.Injective (kgToRed hT o r) ↔ _
  rw [kgToRed,injection_criterion,reduced_kernel hT hr hs,division_iff hr]
  have hk := kernel_chain hT hr hs o
  exact ⟨le_antisymm (hk.1.trans hk.2),fun he => he.ge⟩

def kgField (hT : 0 < T) (x : KG T) := Boson.segal (basis.repr (oneKG hT x))

theorem kgField_project (hT : 0 < T) (x : realPeriod T) :
    kgField hT (Submodule.Quotient.mk x) = periodicField hT x.val := rfl

theorem kgField_covariance (hT : 0 < T) (x y : KG T) :
    ⟪Ω, kgField hT x (kgField hT y Ω)⟫ = covariance (oneKG hT) x y := by
  unfold kgField Ω covariance
  rw [Boson.segal_two_point,basis.repr.inner_map_map]

theorem kgField_ccr (hT : 0 < T) (x y : KG T)
    {v : FullFock} {m : ℕ} (hv : Boson.P m v = v) :
    kgField hT x (kgField hT y v) - kgField hT y (kgField hT x v) =
      comm (oneKG hT) x y • v := by
  unfold kgField comm
  rw [Boson.segal_commute _ _ hv,basis.repr.inner_map_map,basis.repr.inner_map_map]

/-- No choice of a primitive is needed to evaluate the local observable. -/
theorem kgField_local (hT : 0 < T) (hr : 0 < r) (hs : 2*r < T)
    (x y : testD o r) {v : FullFock} {m : ℕ} (hv : Boson.P m v = v) :
    kgField hT (toKG T o r x) (kgField hT (toKG T o r y) v) -
      kgField hT (toKG T o r y) (kgField hT (toKG T o r x) v) =
        (minkForm o r x y - minkForm o r y x) • v := by
  rw [kgField_ccr _ _ _ hv,local_kg_comm hT hr hs]

#print axioms kg_to_reduced_iff
#print axioms kgField_project
#print axioms kgField_covariance
#print axioms kgField_ccr
#print axioms kgField_local


/-- Locality with no PDE premise for the restricted and reduced models,
    together with sharp criteria for the intrinsic equation quotient. -/
structure LocalCCRResult {T : ℝ} (hT : 0 < T) : Prop where
  state : LocalVacuum hT
  projected : ∀ x : realPeriod T,
    kgField hT (Submodule.Quotient.mk x) = periodicField hT x.val
  phase : ∀ (o : ST) (r : ℝ) (hr : 0 < r) (hs : 2*r < T) (x y : testD o r),
    (localRed hT hr hs o).phase (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      multiplier (minkForm o r) x y
  reduced : ∀ (o : ST) (r : ℝ) (hr : 0 < r) (hs : 2*r < T),
    Cocycle.Embeds (localRed hT hr hs o) (globalRed hT)
      (placeReduced hT hr hs o).toAddMonoidHom
  restricted : ∀ o r, Cocycle.Embeds (localRes hT o r) (globalCCR hT)
    (placeRestricted T o r).toAddMonoidHom
  intrinsic : ∀ o r, Cocycle.Embeds (localCCR hT o r) (globalCCR hT)
    (place T o r).toAddMonoidHom ↔ LocalExact T o r
  division : ∀ o r, 0 < r → 2*r < T → DiamondDivision o r →
    Cocycle.Embeds (localCCR hT o r) (globalCCR hT) (place T o r).toAddMonoidHom

theorem localCCRResult (hT : 0 < T) : LocalCCRResult hT where
  state := localVacuum hT
  projected := kgField_project hT
  phase _ _ hr hs := phase_reduced hT hr hs
  reduced o _ hr hs := reduced_faithful hT hr hs o
  restricted := restricted_faithful hT
  intrinsic := kg_faithful_iff hT
  division _ _ hr hs hd := kg_faithful hT hr hs hd

#print axioms localCCRResult
end Detector.Shell
end

namespace Detector.Boson.Smear
open scoped ComplexConjugate
variable {a : ℝ} (p : Smear a)

/-- Concrete field-equation descent and the two unconditional Weyl embeddings
    packaged with the same cut evolution and endpoint obstruction as before. -/
theorem theorem41_with_ccr {T : ℝ} (hT : 0 < T) {u : Space} (hu : ‖u‖ = 1)
    {q : ℕ} (hq : 0 < q) (ha : 0 < a) (haq : a < T/(4*q)) {c : ℝ} (hc : c ≠ 0)
    (hsmall : |c| ≤ ParticleData.Probe.radius (2*(p.modes hT hu).G*T)
      (Real.sqrt (T^2*(p.modes hT hu).weight q))) :
    let d := p.modes hT hu
    let D := d.field.particle c q
    let R := d.field.probe c q
    Shell.LocalCCRResult hT ∧
    (∀ t : ℝ, ∀ m : ℕ, ∀ x : F, P m x = x →
      segal (Shell.basis.repr (d.packet t)) x = d.B t x) ∧
    (∀ x : F, free T T x = x) ∧ harmonic T (q:ℤ) T = 1 ∧
    0 < (q:ℝ)*Real.cos (2*Real.pi*q*a/T)^2 ∧
    (q:ℝ)*Real.cos (2*Real.pi*q*a/T)^2 ≤ T^2*d.weight q ∧
    ∃ W : Joint F ≃ₗᵢ[ℂ] Joint F, D.IsEvolution T W ∧
      R.Endpoint W c (2*d.G*T) (T^2*d.weight q) ∧
      (W : Joint F →L[ℂ] Joint F) ∈ unitary (Joint F →L[ℂ] Joint F) ∧
      (R.channel W : Qubit → Qubit) ≠ id ∧
      (¬ ∃ U : Qubit, ∀ (ρ : Qubit) (i j : Bool), R.channel W ρ i j =
        ∑ k : Bool, ∑ l : Bool, U i k * ρ k l * conj (U j l)) ∧
      ∀ M : Qubit →ₗ[ℂ] Qubit, (∀ ρ, PSD ρ → PSD (M ρ)) → (∀ ρ, tr (M ρ) = tr ρ) →
        ¬ Function.LeftInverse M (R.channel W) := by
  exact ⟨Shell.localCCRResult hT, (p.theorem41_with_local_state hT hu hq ha haq hc hsmall).2⟩

#print axioms theorem41_with_ccr
end Detector.Boson.Smear
