import ControlledFlow
import TraceReturn

/-! For a specified pure detector-field marginal we do not impose a
product ansatz on the full density operator. Positivity forces the
support restriction, and stationarity then removes the on sector. -/
open Detector.Return Detector.FieldCuts
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Autonomy
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def PureMargin (σ : Joint H →L[ℂ] Joint H) (ψ : H) : Prop :=
  ∀ w : H, (σ (pair w 0)) false + (σ (pair 0 w)) true = ⟪ψ,w⟫ • ψ

variable [CompleteSpace H] {κ : Type*} {basis : HilbertBasis κ ℂ (Joint H)}
  {ψ : H} {σ : Joint H →L[ℂ] Joint H}

theorem kill_orthogonal (hd : IsDensity basis σ) (hm : PureMargin σ ψ)
    {w : H} (hw : ⟪ψ,w⟫ = 0) : σ (pair 0 w) = 0 := by
  have h := hm w
  rw [hw,zero_smul] at h
  have he : ⟪pair w 0,σ (pair w 0)⟫ + ⟪pair 0 w,σ (pair 0 w)⟫ = 0 := by
    simp only [inner_split (pair w 0),inner_split (pair 0 w),fst,snd,inner_zero_left,
      add_zero,zero_add,← inner_add_right,h,inner_zero_right]
  have hn : (⟪pair 0 w,σ (pair 0 w)⟫).re = 0 := by
    have hr := congrArg Complex.re he
    simp only [Complex.add_re,Complex.zero_re] at hr
    linarith [hd.2.1 (pair w 0),hd.2.1 (pair 0 w)]
  obtain ⟨R,hR,hr⟩ := operator_root σ hd.1 hd.2.1
  rw [← hr,← hR] at hn
  have hz : R (pair 0 w) = 0 := by
    have : ‖R (pair 0 w)‖ ^ 2 = 0 := by
      simpa [inner_self_eq_norm_sq_to_K,pow_two] using hn
    simpa using this
  rw [← hr,hz,map_zero]

theorem on_support (hd : IsDensity basis σ) (hm : PureMargin σ ψ)
    (hp : ‖ψ‖ = 1) (v : Joint H) : ∃ z : ℂ, (σ v) true = z • ψ := by
  let y := (σ v) true
  let z := ⟪ψ,y⟫
  let w := y - z • ψ
  have ho : ⟪ψ,w⟫ = 0 := by
    simp [w,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hp,z]
  have h : ⟪σ v,pair 0 w⟫ = 0 := by
    rw [hd.1,kill_orthogonal hd hm ho,inner_zero_right]
  have hy : ⟪y,w⟫ = 0 := by simpa only [inner_split (σ v),fst,snd,inner_zero_right,zero_add] using h
  refine ⟨z,sub_eq_zero.mp ?_⟩
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  change ⟪y - z • ψ,w⟫ = 0
  rw [inner_sub_left,hy,inner_smul_left,ho,mul_zero,sub_zero]

theorem unique_off {A B : Flow H} {T : ℝ}
    (hn : ¬ Returns B T ψ) (hp : ‖ψ‖ = 1) (hm : PureMargin σ ψ)
    (hs : σ ∈ recurrent basis ((switch A B).U T)) :
    σ = rankOne (pair ψ 0) := by
  have hd := hs.1
  have he := ((recurrent_iff basis).mp hs).2
  have hy (v : Joint H) : (σ v) true = 0 := by
    obtain ⟨z,hz⟩ := on_support hd hm hp v
    obtain ⟨u,hu⟩ := on_support hd hm hp ((switch A B).U T v)
    rw [← he] at hu
    change B.U T ((σ v) true) = u • ψ at hu
    rw [hz,map_smul] at hu
    by_cases h0 : z = 0
    · rw [hz,h0,zero_smul]
    · exfalso
      apply hn
      refine ⟨z⁻¹ * u,?_⟩
      rw [← smul_smul,← hu,inv_smul_smul₀ h0]
  have hz (w : H) : σ (pair 0 w) = 0 := by
    apply ext_inner_left ℂ
    intro x
    rw [← hd.1,inner_split (σ x),fst,snd,hy,inner_zero_right,inner_zero_left,
      zero_add,inner_zero_right]
  apply ContinuousLinearMap.ext
  intro v
  have hv : σ v = σ (pair (v false) 0) := by
    have hde : v = pair (v false) 0 + pair 0 (v true) := by
      apply PiLp.ext
      intro i
      cases i <;> simp
    exact (congrArg σ hde).trans (by rw [map_add,hz,add_zero])
  have hm' := hm (v false)
  rw [hy,add_zero,← hv] at hm'
  change σ v = ⟪pair ψ 0,v⟫ • pair ψ 0
  rw [inner_split (pair ψ 0),fst,snd,inner_zero_left,add_zero,pair_scale,smul_zero]
  exact (pair_split (σ v)).symm.trans ((pair_equal).mpr ⟨hm',hy v⟩)

#print axioms kill_orthogonal
#print axioms on_support
#print axioms unique_off
end Detector.Autonomy
