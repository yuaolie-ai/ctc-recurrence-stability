import PulseObstruction
import CompactTime
import ResonantBlock

/-! An explicit qubit with arbitrary spectator or field Hilbert space.
The baseline evolution can entangle both subsystems. The added
Hamiltonian changes the detector splitting alone. -/
open Filter Topology Detector.Return
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Pulse.Qubit
open Detector.FieldCuts Detector.Resonant
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def Z : Joint F →L[ℂ] Joint F := FieldCuts.block (read false) (-(read true))

theorem apply_Z (x y : F) : Z (pair x y) = pair x (-y) := rfl

theorem hermitian (x y : Joint F) : ⟪x,Z y⟫ = ⟪Z x,y⟫ := by
  rw [inner_split,inner_split (Z x)]
  change ⟪x false,y false⟫ + ⟪x true,-y true⟫ =
    ⟪x false,y false⟫ + ⟪-x true,y true⟫
  rw [inner_neg_left,inner_neg_right]

def psi (v : F) := plus (pair v 0) (pair 0 v)
def test (v : F) := minus (pair v 0) (pair 0 v)

theorem z_maps (v : F) : Z (psi v) = test v := by
  have h : Z (pair (0:F) v) = -pair 0 v := by
    ext i
    cases i <;> simp [apply_Z]
  rw [psi,test,plus,minus,map_smul,map_add,h,apply_Z,neg_zero,sub_eq_add_neg]

theorem witness {v : F} (hv : ‖v‖ = 1) :
    ‖psi v‖ = 1 ∧ ‖test v‖ = 1 ∧ ⟪test v,psi v⟫ = 0 ∧ ⟪test v,Z (psi v)⟫ = 1 := by
  have h₀ : ‖pair v 0‖ = 1 := by
    have h := norm_split (pair v 0)
    simp [hv] at h
    apply h.resolve_right
    intro hn
    linarith [norm_nonneg (pair v 0)]
  have h₁ : ‖pair 0 v‖ = 1 := by
    have h := norm_split (pair 0 v)
    simp [hv] at h
    apply h.resolve_right
    intro hn
    linarith [norm_nonneg (pair 0 v)]
  have ho : ⟪pair v 0,pair 0 v⟫ = 0 := by rw [inner_split]; simp
  obtain ⟨hp,hm,hh⟩ := orthonormal_pair h₀ h₁ ho
  refine ⟨hp,hm,inner_eq_zero_symm.mp hh,?_⟩
  rw [z_maps,inner_self_eq_norm_sq_to_K,test,hm]
  simp

variable [CompleteSpace F]

theorem detector_only (B : Probe (Joint F)) (hZ : B.V = Z)
    (v : F) (hv : ‖v‖ = 1) :
    ∃ d : ℝ, 0 < d ∧ d < B.T ∧ ∀ q : Gate B.T, Probe.Inside q d →
    (⟪test v,B.K q (psi v)⟫ ≠ 0 ∧
    ∀ᶠ c in 𝓝[≠] (0:ℝ), ¬ (B.Returns q (psi v) 0 ∧ B.Returns q (psi v) c)) := by
  obtain ⟨ha,_,ho,hm⟩ := witness hv
  have hn : ⟪test v,B.V (psi v)⟫ ≠ 0 := by rw [hZ,hm]; exact one_ne_zero
  obtain ⟨d,hd,ht,hk⟩ := B.short _ _ hn
  exact ⟨d,hd,ht,fun q hq => ⟨hk q hq,B.cannot_both q ha ho (hk q hq)⟩⟩

/-- Only the one preparation psi v is required to be independently
available at zero and along a sequence of nonzero amplitudes. -/
theorem no_ctc_detector {L : Type*} (C : L → Prop)
    (allow : L → (B : Probe (Joint F)) → Gate B.T → Joint F → ℝ → Prop)
    (access : ∀ l, C l → ∃ (B : Probe (Joint F)) (v : F),
      B.V = Z ∧ ‖v‖ = 1 ∧ B.Switchable (allow l B) (psi v))
    (consistency : ∀ l, C l → ∀ B : Probe (Joint F), B.Stable (allow l B)) :
    ¬ ∃ l, C l := by
  refine no_ctc C allow ?_ consistency
  intro l hl
  obtain ⟨B,v,hZ,hv,h⟩ := access l hl
  obtain ⟨ha,_,ho,hm⟩ := witness hv
  exact ⟨B,psi v,test v,ha,ho,by rw [hZ,hm]; exact one_ne_zero,h⟩

#print axioms hermitian
#print axioms z_maps
#print axioms witness
#print axioms detector_only
#print axioms no_ctc_detector
end Detector.Pulse.Qubit
