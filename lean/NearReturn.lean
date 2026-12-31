import WeakBank
import ExactSelection

/-! Two limits that should not be identified. A sequence of orthogonal
programs can have vanishing one-turn residual while the exact gap stays
positive. Small changes to a *returning input vector* have small gap. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
namespace Detector.Autonomy
open Detector.Return

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {κ : Type*} (basis : HilbertBasis κ ℂ H) {A : Flow H} {T : ℝ}

theorem near_return {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : Returns A T y) :
    0 ≤ singularGap basis x (A.U T) ∧ singularGap basis x (A.U T) ≤ 2 * ‖x-y‖ := by
  have he : singularGap basis x (A.U T) = gap x (A.U T) :=
    congrArg sInf (singular_costs_eq basis hx _)
  rw [he]
  obtain ⟨hs,hc⟩ := (recurrent_iff basis).mp (rank_returns basis hy h)
  have hm : distance x (rankOne y) ∈ costs x (A.U T) := ⟨rankOne y,hs,hc,rfl⟩
  refine ⟨le_csInf ⟨_,hm⟩ (costs_lower x _),
    (csInf_le ⟨_,costs_lower x (A.U T)⟩ hm).trans (Detector.Return.distance_le ?_)⟩
  intro v hv
  have hp : (⟪v,rankOne y v⟫).re = ‖⟪y,v⟫‖^2 := by
    change (⟪v,⟪y,v⟫ • y⟫).re = _
    rw [inner_smul_right,← inner_conj_symm v y,Complex.mul_conj]
    rw [Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have hb (u : H) (hu : ‖u‖ = 1) : ‖⟪u,v⟫‖ ≤ 1 := by
    simpa [hu] using (norm_inner_le_norm (𝕜 := ℂ) u v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  have hd : |‖⟪x,v⟫‖ - ‖⟪y,v⟫‖| ≤ ‖x-y‖ := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← inner_sub_left]
    exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  rw [hp,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (by linarith [hb x hx,hb y hy]) hd (abs_nonneg _) (by norm_num)

namespace Field
open Detector.Boson Detector.Boson.Graph Detector.Boson.Smear CountableFlow
local notation "J" => CountableFlow.insert

theorem vanishing_residual {T a : ℝ} {q : ℕ} (p : Smear a)
    (hT : 0 < T) (hq : 0 < q) (ha : 0 < a) (haq : a < T/(4*q))
    {ρ : ℝ} (hρ : 0 < ρ) :
    let d := p.modes hT referenceAxis_unit
    let ψ := (d.field.probe 0 q).e
    let U := (ladder d q hT ρ).U T
    Tendsto (fun n : ℕ => ‖U (J (n+1) ψ) - (-1:ℂ)^q • J (n+1) ψ‖) atTop (𝓝 0) := by
  let d := p.modes hT referenceAxis_unit
  let ψ := (d.field.probe 0 q).e
  let g := fun n : ℕ => setting ρ (n+1)
  have hun := (theorem42_full.{0,0} p hT hq ha haq).2.2.2.1
  have ht : Tendsto g atTop (𝓝 0) := (tendsto_nhdsWithin_iff.mp (weak_limit hρ)).1
  have hz : Tendsto (fun n => ‖group d q hT (g n) T ψ - (-1:ℂ)^q • ψ‖) atTop (𝓝 0) := by
    simpa [Function.comp_def,ψ,d] using
      ((hun.comp ht).sub (tendsto_const_nhds (x := (-1:ℂ)^q • ψ))).norm
  apply hz.congr
  intro n
  dsimp only [ladder]
  rw [bank_insert,← map_smul,← map_sub,LinearIsometry.norm_map]
  rfl

#print axioms near_return
#print axioms vanishing_residual
end Field
end Detector.Autonomy
