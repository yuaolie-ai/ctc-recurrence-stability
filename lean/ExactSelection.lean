import FockControl
import MixedRegister

/-! Exact classification among all invariant joint density operators
whose detector-field marginal is the prescribed pure preparation. -/
open Detector.Return Detector.FieldCuts
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Autonomy

theorem rank_returns {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {κ : Type*} (basis : HilbertBasis κ ℂ H)
    {A : Flow H} {T : ℝ} {v : H} (hv : ‖v‖ = 1) (hr : Returns A T v) :
    rankOne v ∈ recurrent basis (A.U T) := by
  apply (recurrent_iff basis).mpr
  obtain ⟨z,hz⟩ := hr
  have he : ‖z‖ = 1 := by
    have := congrArg norm hz
    simpa [norm_smul,hv] using this.symm
  constructor
  · refine ⟨?_,Unit,inferInstance,fun _ => 1,fun _ => v,fun _ => zero_le_one,
      by simp,fun _ => hv,?_⟩
    · intro x y
      change ⟪⟪v,x⟫ • v,y⟫ = ⟪x,⟪v,y⟫ • v⟫
      rw [inner_smul_left,inner_smul_right,inner_conj_symm,mul_comm]
    · intro x
      simp [rankOne]
  · intro x
    change A.U T (⟪v,x⟫ • v) = ⟪v,A.U T x⟫ • v
    rw [map_smul,← (A.U T).inner_map_map v x,hz,inner_smul_left,smul_smul,
      mul_right_comm,Complex.conj_mul',he]
    simp

theorem off_margin {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ψ : H) :
    PureMargin (rankOne (pair ψ 0)) ψ := by
  intro w
  change (⟪pair ψ 0,pair w 0⟫ • pair ψ 0) false +
    (⟪pair ψ 0,pair 0 w⟫ • pair ψ 0) true = _
  simp only [pair_scale,fst,snd,smul_zero,add_zero,inner_split (pair ψ 0),inner_zero_left]

namespace Field
open Detector.Boson Detector.Boson.Smear
variable {T a : ℝ} {q : ℕ} (p : Smear a)

theorem exact_selection (hT : 0 < T) (hq : 0 < q) (ha : 0 < a) (haq : a < T/(4*q))
    {κ : Type*} (b : HilbertBasis κ ℂ (Joint Sys)) :
    let d := p.modes hT referenceAxis_unit
    let ψ := (d.field.probe 0 q).e
    let cutoff := ParticleData.Probe.radius (2*d.G*T) (Real.sqrt (T^2*d.weight q))
    0 < cutoff ∧ ∀ c, c ≠ 0 → |c| ≤ cutoff →
      ∀ σ, (σ ∈ recurrent b ((apparatus d q hT c).U T) ∧ PureMargin σ ψ) ↔
        σ = rankOne (pair ψ 0) := by
  let d := p.modes hT referenceAxis_unit
  let ψ := (d.field.probe 0 q).e
  have hp : ‖ψ‖ = 1 := (d.field.probe 0 q).en
  have hn : ‖pair ψ 0‖ = 1 := by
    have h := norm_split (pair ψ 0)
    simp [hp] at h
    apply h.resolve_right
    intro he
    linarith [norm_nonneg (pair ψ 0)]
  obtain ⟨hr,hs⟩ := selected p hT hq ha haq
  refine ⟨hr,?_⟩
  intro c hc hk σ
  obtain ⟨hoff,hon,_⟩ := hs c hc hk
  have hbad : ¬ Returns (branch d q hT c) T ψ :=
    fun h => hon ((on_return _ _ _ _).mpr h)
  constructor
  · rintro ⟨he,hm⟩
    exact unique_off hbad hp hm he
  · intro he
    rw [he]
    exact ⟨rank_returns b hn (hoff ψ),off_margin ψ⟩

#print axioms rank_returns
#print axioms off_margin
#print axioms exact_selection
end Field
end Detector.Autonomy
