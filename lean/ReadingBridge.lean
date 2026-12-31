import ReadingModels
import SpinAnalyticEndpoint
import LatSmoothExample

/-! Links to the concrete models of sections 2, 3 and 7. -/
open scoped ComplexInnerProductSpace
open Detector Detector.Reading Detector.Resonant Detector.Tolerance Detector.Return
open Detector.FieldCuts Detector.Autonomy
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
namespace Detector.Reading

/-- A metric-preserving transport that carries the generating vector along
the orbit supplies the constant-speed premise used in proper_time. -/
theorem orbit_speed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ξ : ℝ → V) (g : ℝ → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (push : ℝ → V →ₗ[ℝ] V)
    (hiso : ∀ t x y, g t (push t x) (push t y) = g 0 x y)
    (hgen : ∀ t, push t (ξ 0) = ξ t) (t : ℝ) :
    g t (ξ t) (ξ t) = g 0 (ξ 0) (ξ 0) := by
  simpa only [hgen] using hiso t (ξ 0) (ξ 0)

theorem pair_data {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (z : V) (hz : ‖z‖ = 1) :
    ‖pair z 0‖ = 1 ∧ ‖pair 0 z‖ = 1 ∧ ⟪pair z 0,pair 0 z⟫ = 0 := by
  refine ⟨?_,?_,?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_split]; simp [hz]
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_split]; simp [hz]
  · rw [inner_split]; simp

/-- 07. Independent controls, with an actual two-mode unitary. -/
def interferometer (u v : ℝ) : Joint ℂ ≃ₗᵢ[ℂ] Joint ℂ :=
  controlled (SmoothExample.phaseGate (-u)) (SmoothExample.phaseGate (-v))

theorem two_knobs (u v : ℝ) :
    let x := pair (1:ℂ) 0
    let y := pair 0 (1:ℂ)
    let U := interferometer u v
    U x = ph u • x ∧ U y = ph v • y ∧
    ‖⟪plus x (-y),U (plus x y)⟫‖^2 = Real.sin ((u-v)/2)^2 := by
  intro x y U
  have ha : U x = ph u • x := by
    change pair (Spectral.wave 1 (-u) * 1) (Spectral.wave 1 (-v) * 0) = _
    simp [x,pair_scale,Spectral.wave,ph]
  have hb : U y = ph v • y := by
    change pair (Spectral.wave 1 (-u) * 0) (Spectral.wave 1 (-v) * 1) = _
    simp [y,pair_scale,Spectral.wave,ph]
  obtain ⟨hx,hy,ho⟩ := pair_data (1:ℂ) norm_one
  have h := dark hx hy ho ha hb
  exact ⟨ha,hb,h.1.trans h.2⟩
end Detector.Reading

namespace Detector.Boson.Weyl
open Detector.General.Source Detector.Shell
variable {T : ℝ} (hT : 0<T) (g : Coeff Shell.Labels)
include hT

/-- 24. The two occupied shells are numbered 0 and 1 internally. Angular
indices are summed, so there is no restriction to a radial direction. -/
theorem two_shell_shift (g₀ : ℝ)
    (h0 : (∑' j : Shell.Index, ‖g (0,j)‖^2) = g₀^2)
    (h1 : (∑' j : Shell.Index, ‖g (1,j)‖^2) = g₀^2)
    (hs : ∀ n : ℕ, 2 ≤ n → ∀ j, g (n,j) = 0) :
    S T g = 3*g₀^2/(2*(2*Real.pi/T)) := by
  rw [S_shells hT,tsum_eq_sum (s := Finset.range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one,h0,h1]
    push_cast
    ring
  · intro n hn
    rw [Finset.mem_range,not_lt] at hn
    simp [hs n hn]

/-- 25. The occupation calculation agrees with the full source dynamics
on every field vector, not only on a finite-particle core. -/
theorem occupation_phase (α : ℝ) (n m : ℕ) (x : F) :
    let ω := 2*Real.pi/T
    flow hT g α 0 T x = Spectral.wave T (n*ω + m*(2*ω) - α^2*S T g) • x := by
  intro ω
  have ht : T*ω = 2*Real.pi := by dsimp [ω]; field_simp
  rw [sector_phase,(turns n m ω T (S T g) α ht).1,(turns n m ω T (S T g) α ht).2]
  have e : -T * (0-α^2*S T g) = T*α^2*S T g := by ring
  rw [Detector.Return.phase,e]
  rfl

/-- 26 and section 7.2. On the same equal-spin input with the very same
field vector on each arm, compute the dark probability, residual and
optimal price against arbitrary joint normal states in the actual spin flow. -/
theorem spin_readout {ω : ℝ} {q : ℕ} (hw : ω*T = 2*Real.pi*q)
    (l m u : ℝ) (z : F) (hz : ‖z‖=1) (ε : ℝ) (he : 0 ≤ ε) :
    let x := pair z 0
    let y := pair 0 z
    let U := spinEnd hT g ω (l,m,u)
    let s := |Real.sin (T*(u-2*S T g*m*l))|
    ‖⟪plus x (-y),U (plus x y)⟫‖^2 = s^2 ∧
    Tolerance.residual U (rankOne (plus x y)) = s ∧
    IsLeast (admissibleCosts (plus x y) U ε) (price s ε) := by
  intro x y U s
  let a := -T * (branch ω (S T g) l m u (-1))
  let b := -T * (branch ω (S T g) l m u 1)
  have hA : U x = ph a • x := by
    rw [show U = spinEnd hT g ω (l,m,u) from rfl,spin_formula]
    simp only [x,pair_scale,fst,snd,smul_zero]
    rfl
  have hB : U y = ph b • y := by
    rw [show U = spinEnd hT g ω (l,m,u) from rfl,spin_formula]
    simp only [y,pair_scale,fst,snd,smul_zero]
    rfl
  have hdelta : (a-b)/2 = T*(u-2*S T g*m*l)+q*Real.pi := by
    dsimp [a,b,branch]
    linear_combination hw/2
  have hsep : |Real.sin ((a-b)/2)| = s := by
    rw [hdelta,Real.sin_add_nat_mul_pi,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  obtain ⟨hx,hy,ho⟩ := pair_data z hz
  have hd := dark hx hy ho hA hB
  refine ⟨?_,(target_residual hx hy ho hA hB).trans hsep,?_⟩
  · rw [hd.1,hd.2,← hsep,sq_abs]
  · have hr := sharp_price hx hy ho hA hB he
    have hq : ‖ph a * (starRingEnd ℂ) (ph b)-1‖/2 = s := (chord a b).trans hsep
    rwa [hq] at hr
end Detector.Boson.Weyl

#print axioms Detector.Reading.orbit_speed
#print axioms Detector.Reading.pair_data
#print axioms Detector.Reading.two_knobs
#print axioms Detector.Boson.Weyl.two_shell_shift
#print axioms Detector.Boson.Weyl.occupation_phase
#print axioms Detector.Boson.Weyl.spin_readout
