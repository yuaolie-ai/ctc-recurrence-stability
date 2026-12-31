import FockControl
import CountableFlow

/-! One fixed autonomous group with countably many orthogonal settings. -/
open Filter Topology Asymptotics
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace Detector.Autonomy.Field
open Detector.Boson Detector.Boson.Graph Detector.Boson.Smear
open Detector.Return CountableFlow
local notation "J" => CountableFlow.insert

def setting (ρ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => ρ / ((n:ℝ)+1)

theorem weak_setting {ρ : ℝ} (h : 0 < ρ) (n : ℕ) :
    0 < setting ρ (n+1) ∧ |setting ρ (n+1)| ≤ ρ := by
  rw [setting]
  have hd : 0 < (n:ℝ)+1 := by positivity
  have hpos := div_pos h hd
  rw [abs_of_pos hpos]
  exact ⟨hpos,div_le_self h.le (by simp)⟩

theorem weak_limit {ρ : ℝ} (h : 0 < ρ) :
    Tendsto (fun n : ℕ => setting ρ (n+1)) atTop (𝓝[≠] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,Eventually.of_forall fun n => (weak_setting h n).1.ne'⟩
  simpa [setting,div_eq_mul_inv] using
    (tendsto_const_nhds (x := ρ)).mul tendsto_one_div_add_atTop_nhds_zero_nat

def ladder (d : Profile) (q : ℕ) (ht : 0 < d.T) (ρ : ℝ) : Flow (Register Sys) :=
  bank (fun n => branch d q ht (setting ρ n))

variable {T a : ℝ} {q : ℕ} (p : Smear a)

theorem single_machine (hT : 0 < T) (hq : 0 < q) (ha : 0 < a) (haq : a < T/(4*q)) :
    let d := p.modes hT referenceAxis_unit
    let ψ := (d.field.probe 0 q).e
    let ρ := ParticleData.Probe.radius (2*d.G*T) (Real.sqrt (T^2*d.weight q))
    let A := ladder d q hT ρ
    0 < ρ ∧ Tendsto (fun n : ℕ => setting ρ (n+1)) atTop (𝓝[≠] (0:ℝ)) ∧
    (∀ x, Returns A T (J 0 x)) ∧
    (∀ n : ℕ, ¬ Returns A T (J (n+1) ψ)) ∧
    ∀ (X : Register Sys) (n : ℕ) (u : ℂ), u ≠ 0 → X (n+1) = u • ψ → ¬ Returns A T X := by
  let d := p.modes hT referenceAxis_unit
  let ψ := (d.field.probe 0 q).e
  let ρ := ParticleData.Probe.radius (2*d.G*T) (Real.sqrt (T^2*d.weight q))
  obtain ⟨hp,hn⟩ := nonreturn p hT hq ha haq
  have bad (n : ℕ) : ¬ Returns (branch d q hT (setting ρ (n+1))) T ψ := by
    rintro ⟨z,hz⟩
    exact hn _ (weak_setting hp n).1.ne' (weak_setting hp n).2 z hz
  refine ⟨hp,weak_limit hp,?_,?_,?_⟩
  · intro x
    apply (returns_insert _ _ _ _).mpr
    exact ⟨(-1:ℂ)^q,(free_group d q hT T x).trans (freeJoint_closes hT q x)⟩
  · intro n
    exact mt (returns_insert _ _ _ _).mp (bad n)
  intro X n u hu hX hr
  obtain ⟨z,hz⟩ := (returns_iff _ _ _).mp hr
  have he := hz (n+1)
  rw [hX,map_smul,smul_comm z u] at he
  exact bad n ⟨z,(smul_right_injective Sys hu) he⟩

#print axioms weak_setting
#print axioms weak_limit
#print axioms single_machine

/-- One fixed full unitary. Only the target program basis vector moves.
Competitors are arbitrary invariant joint density operators, even if there
are cross-sector phase degeneracies or accumulation of eigenphases. -/
theorem ladder_gap (hT : 0 < T) (hq : 0 < q) (ha : 0 < a) (haq : a < T/(4*q))
    {κ : Type*} (b : HilbertBasis κ ℂ (Register Sys)) {ρ : ℝ} (hρ : 0 < ρ) :
    let d := p.modes hT referenceAxis_unit
    let ψ := (d.field.probe 0 q).e
    let U := (ladder d q hT ρ).U T
    let D := fun n => singularGap b (J (n+1) ψ) U
    (recurrent b U).Nonempty ∧
      ((fun n => D n - 1/2) =O[atTop] (fun n => (setting ρ (n+1))^2)) ∧
      Tendsto D atTop (𝓝 (1/2:ℝ)) := by
  let d := p.modes hT referenceAxis_unit
  let ψ := (d.field.probe 0 q).e
  let U := (ladder d q hT ρ).U T
  let g := fun n : ℕ => setting ρ (n+1)
  let I := fun n : ℕ => (J (n+1) : Sys →ₗᵢ[ℂ] Register Sys)
  let D := fun n => singularGap b (I n ψ) U
  have hn := (d.field.probe 0 q).en
  obtain ⟨W,hW,_,_,hr,_,_⟩ := p.theorem41_and_42 hT hq ha haq
  obtain ⟨β,hβ,ho,hc⟩ := physical_continuation d q hT hq (Real.sqrt_pos.mp hr) hW
  have hp : (-1:ℂ)^q ≠ 0 := by simp
  obtain ⟨K,hK⟩ := split_of_branches hT hr hp (branches_of_block hT hr hp hn hβ ho hc)
  have ht : Tendsto g atTop (𝓝[≠] (0:ℝ)) := weak_limit hρ
  have hu (n : ℕ) (x : Sys) : U (I n x) = (-1:ℂ)^q • I n (W (g n) x) := by
    unfold U ladder I
    rw [bank_insert]
    exact (congrArg (I n) (period_all d q hT (g n) (hW _) x)).trans (map_smul _ _ _)
  have hh : ∀ᶠ n in atTop, (recurrent b U).Nonempty ∧
      ‖D n - 1/2‖ ≤ K^2/2 * ‖(g n)^2‖ := by
    filter_upwards [ht.eventually hK] with n hc'
    obtain ⟨x,y,z,w,hx,hy,hxy,hzx,hwy,hne,hr'⟩ := hc'
    have he : U (I n x) = ((-1:ℂ)^q*z) • I n x := by rw [hu,hzx,map_smul,smul_smul]
    have hf : U (I n y) = ((-1:ℂ)^q*w) • I n y := by rw [hu,hwy,map_smul,smul_smul]
    have h₁ := ((I n).norm_map x).trans hx
    have h₂ := ((I n).norm_map y).trans hy
    have h₃ := ((I n).inner_map_map x y).trans hxy
    have h₄ : ‖I n ψ‖ = 1 := ((I n).norm_map ψ).trans hn
    have h₅ : (-1:ℂ)^q*z ≠ (-1:ℂ)^q*w := fun h => hne (mul_left_cancel₀ hp h)
    obtain ⟨_,σ,hs,hu',_⟩ := (two_sided h₁ h₂ h₃ h₄ he hf h₅).1
    refine ⟨⟨σ,(recurrent_iff b).mpr ⟨hs,hu'⟩⟩,?_⟩
    have heq : D n = gap (I n ψ) U := congrArg sInf (singular_costs_eq b h₄ _)
    rw [heq,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (g n))]
    apply (quadratic_gap h₁ h₂ h₃ h₄ he hf h₅).trans
    rw [← map_smul,← map_add,← map_sub,(I n).norm_map]
    have ha' := pow_le_pow_left₀ (norm_nonneg _) hr' 2
    rw [mul_pow,sq_abs] at ha'
    linarith
  have hO : (fun n => D n - 1/2) =O[atTop] (fun n => (g n)^2) :=
    IsBigO.of_bound (K^2/2) (hh.mono fun _ hc' => hc'.2)
  obtain ⟨_,hne,_⟩ := hh.exists
  refine ⟨hne,hO,?_⟩
  have hzero : Tendsto (fun n => (g n)^2) atTop (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_iff.mp ht).1.pow 2
  change Tendsto D atTop (𝓝 (1/2:ℝ))
  simpa using (hO.trans_tendsto hzero).add (tendsto_const_nhds (x := (1/2:ℝ)))

#print axioms ladder_gap
end Detector.Autonomy.Field
