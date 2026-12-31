import PeriodCharacter
/-! Operational hypotheses are separated from group theory. We use bounded
observables, e.g. effects, and one sector. No identity between the two
group generators or between the two unitary groups is an input. -/
open Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Periods
open Detector.Orbit Detector.Orbit.Seam Detector.Generator

namespace Axial
open Detector.Spectral Real
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D B : H → H → Prop} {G V : ℝ → H ≃ₗᵢ[ℂ] H}

variable {ι : Type*} {O : ι → ℝ → H →L[ℂ] H} {k : ℝ}

def Separates (O : ι → ℝ → H →L[ℂ] H) : Prop :=
  ∀ x y : H, ‖x‖ = 1 → ‖y‖ = 1 →
    (∀ i, ⟪x,O i 0 x⟫ = ⟪y,O i 0 y⟫) →
    ∀ b : H, ‖b‖ = 1 → ‖⟪b,x⟫‖^2 = ‖⟪b,y⟫‖^2

def Covariant (O : ι → ℝ → H →L[ℂ] H) (V : ℝ → H ≃ₗᵢ[ℂ] H) : Prop :=
  ∀ i φ b x, (V b).symm (O i φ (V b x)) = O i (φ+b) x

def Observed (O : ι → ℝ → H →L[ℂ] H) (G : ℝ → H ≃ₗᵢ[ℂ] H) (k : ℝ) : Prop :=
  ∀ t i x, ‖x‖ = 1 → ⟪G t x,O i 0 (G t x)⟫ = ⟪x,O i (k*t) x⟫

theorem expectation (hc : Covariant O V) (i : ι) (x : H) (b : ℝ) :
    ⟪V b x,O i 0 (V b x)⟫ = ⟪x,O i b x⟫ := by
  have he := hc i 0 b x
  rw [zero_add] at he
  rw [← he,← (V b).inner_map_map x ((V b).symm _), LinearIsometryEquiv.apply_symm_apply]

theorem rotation (a : H) (ha : ‖a‖=1) (sep : Separates O) (hc : Covariant O V)
    (single : ∀ i, O i (2*π) = O i 0) : Scalar (V (2*π)) := by
  have he : Calibrated (V (2*π)) (LinearIsometryEquiv.refl ℂ H) := by
    intro x y hx hy
    apply sep (V (2*π) x) x (by rw [LinearIsometryEquiv.norm_map,hx]) hx _ y hy
    intro i; rw [expectation hc,single]
  obtain ⟨z,_,hz⟩ := (up_to_phase _ _ a ha).mp he
  exact ⟨z,hz⟩

theorem statistics (sep : Separates O) (hc : Covariant O V)
    (readout : Observed O G k) (t : ℝ) : Calibrated (G t) (V (k*t)) := by
  intro x b hx hb
  apply sep _ _ (by rw [LinearIsometryEquiv.norm_map,hx])
    (by rw [LinearIsometryEquiv.norm_map,hx]) _ b hb
  intro i
  rw [readout t i x hx,expectation hc]

theorem lift (u : Autonomous D G) (v : Autonomous B V) (a : H) (ha : ‖a‖=1)
    (h : ∀ t, Calibrated (G t) (V (k*t))) :
    ∃ c : ℝ, ∀ t x, G t x = wave t c • V (k*t) x := by
  let f : ℝ → ℂ := fun t => ⟪V (k*t) a,G t a⟫
  have hcont : Continuous f :=
    ((v.strong a).comp ((continuous_const (y := k)).mul continuous_id)).inner (u.strong a)
  have hrep : ∀ t, ‖f t‖ = 1 ∧ ∀ x, G t x = f t • V (k*t) x := by
    intro t
    obtain ⟨z,hm,hz⟩ := (up_to_phase _ _ a ha).mp (h t)
    have hf : f t = z := by
      dsimp [f]
      rw [hz,inner_smul_right,inner_self_eq_norm_sq_to_K,LinearIsometryEquiv.norm_map,ha]
      simp
    rw [hf];exact ⟨hm,hz⟩
  have hp (t : ℝ) := (hrep t).2
  have hzero : f 0 = 1 := by
    simp [f,u.zero,v.zero,inner_self_eq_norm_sq_to_K,ha]
  have hadd (s t : ℝ) : f (s+t) = f s * f t := by
    have hn : V (k*(s+t)) a ≠ 0 := by
      intro hz
      have he := (V (k*(s+t))).norm_map a
      simp [hz,ha] at he
    apply smul_left_injective ℂ hn
    dsimp only
    rw [← hp,u.add,hp t,map_smul,hp s,mul_add,v.add,smul_smul,mul_comm (f t)]
  obtain ⟨c,hc⟩ := Character.phase hcont hzero hadd (fun t => (hrep t).1)
  exact ⟨c,fun t x => by rw [← hc]; exact hp t x⟩

theorem identified (u : Autonomous D G) (v : Autonomous B V) (a : H) (ha : ‖a‖=1)
    (sep : Separates O) (hc : Covariant O V) (readout : Observed O G k) :
    ∃ c : ℝ, ∀ t x, G t x = wave t c • V (k*t) x :=
  lift u v a ha (statistics sep hc readout)

end Axial
end Detector.Periods

#print axioms Detector.Periods.Axial.expectation
#print axioms Detector.Periods.Axial.rotation
#print axioms Detector.Periods.Axial.statistics
#print axioms Detector.Periods.Axial.lift
#print axioms Detector.Periods.Axial.identified
