import MarginalTrial
import ControlledFlow

/-! Compatibility of the marginal state with a prescribed probability
of the on program. Off-diagonal coherences are allowed throughout. -/
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
namespace Detector.Marginal
open Detector.Return Detector.FieldCuts Detector.Autonomy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι : Type*} (b : HilbertBasis ι ℂ H) {p : ℝ}
  {V U : H ≃ₗᵢ[ℂ] H} {A B ρ τ : H →L[ℂ] H} {σ : Joint H →L[ℂ] Joint H}

def BranchState (V : H ≃ₗᵢ[ℂ] H) (ρ : H →L[ℂ] H) : Prop :=
  NormalState ρ ∧ ∀ x, V (ρ x) = ρ (V x)

def LeftBlock (σ : Joint H →L[ℂ] Joint H) : H →L[ℂ] H :=
  (read false).comp (σ.comp (FieldCuts.join.comp (ContinuousLinearMap.inl ℂ H H)))

def RightBlock (σ : Joint H →L[ℂ] Joint H) : H →L[ℂ] H :=
  (read true).comp (σ.comp (FieldCuts.join.comp (ContinuousLinearMap.inr ℂ H H)))

def dataMargin (σ : Joint H →L[ℂ] Joint H) : H →L[ℂ] H :=
  LeftBlock σ + RightBlock σ

def diagJoint (A B : H →L[ℂ] H) : Joint H →L[ℂ] Joint H :=
  FieldCuts.block (A.comp (read false)) (B.comp (read true))

/-- The traces of the two compressions sum to one. -/
def ProgramState (V U : H ≃ₗᵢ[ℂ] H) (p : ℝ) (σ : Joint H →L[ℂ] Joint H) : Prop :=
  (∀ x y, ⟪σ x,y⟫ = ⟪x,σ y⟫) ∧ (∀ x, 0 ≤ (⟪x,σ x⟫).re) ∧
  HasSum (fun i => (⟪b i,LeftBlock σ (b i)⟫).re) (1-p) ∧
  HasSum (fun i => (⟪b i,RightBlock σ (b i)⟫).re) p ∧
  ∀ x, controlled V U (σ x) = σ (controlled V U x)

private theorem trace_zero [CompleteSpace H]
    (hs : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫) (hn : ∀ x, 0 ≤ (⟪x,A x⟫).re)
    (ht : HasSum (fun i => (⟪b i,A (b i)⟫).re) 0) : A = 0 := by
  obtain ⟨R,hR,hr⟩ := operator_root A hs hn
  have hk (i : ι) : R (b i) = 0 := by
    have he := le_antisymm ((ht.summable.le_tsum i (fun j _ => hn (b j))).trans_eq ht.tsum_eq)
      (hn (b i))
    rw [← hr,← hR] at he
    have hz : ‖R (b i)‖^2 = 0 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).trans he
    simpa using hz
  apply ContinuousLinearMap.ext
  intro x
  rw [← hr]
  have hz : R x = 0 := by
    have hh := R.hasSum (b.hasSum_repr x)
    simp only [map_smul,hk,smul_zero] at hh
    exact hh.unique hasSum_zero
  rw [hz,map_zero]
  rfl

private theorem normalize_block [CompleteSpace H] (hp : 0 ≤ p)
    (hex : ∃ ρ, BranchState V ρ)
    (hs : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫) (hn : ∀ x, 0 ≤ (⟪x,A x⟫).re)
    (ht : HasSum (fun i => (⟪b i,A (b i)⟫).re) p)
    (hc : ∀ x, V (A x) = A (V x)) :
    ∃ ρ, BranchState V ρ ∧ A = (p:ℂ) • ρ := by
  rcases hp.eq_or_lt with h|h
  · subst p
    obtain ⟨ρ,hρ⟩ := hex
    exact ⟨ρ,hρ,by rw [trace_zero b hs hn ht,Complex.ofReal_zero,zero_smul]⟩
  refine ⟨((p⁻¹:ℝ):ℂ) • A,⟨(density_iff b).mp ⟨?_,?_,?_⟩,?_⟩,?_⟩
  · intro x y
    simp only [ContinuousLinearMap.smul_apply,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,hs]
  · intro x
    rw [ContinuousLinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul]
    exact mul_nonneg (inv_nonneg.mpr hp) (hn x)
  · simp only [ContinuousLinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul]
    simpa only [inv_mul_cancel₀ h.ne'] using ht.mul_left p⁻¹
  · intro x
    rw [ContinuousLinearMap.smul_apply,map_smul,hc,ContinuousLinearMap.smul_apply]
  · rw [Complex.ofReal_inv,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr h.ne')]

theorem compress_program [CompleteSpace H]
    (hv : ∃ ρ, BranchState V ρ) (hu : ∃ τ, BranchState U τ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hσ : ProgramState b V U p σ) :
    ∃ ρ τ, BranchState V ρ ∧ BranchState U τ ∧ dataMargin σ = mix p ρ τ := by
  obtain ⟨hs,hn,hl,hr,hc⟩ := hσ
  have hL : ∃ ρ, BranchState V ρ ∧ LeftBlock σ = ((1-p:ℝ):ℂ) • ρ := by
    refine normalize_block b (sub_nonneg.mpr hp') hv ?_ ?_ hl ?_
    · intro x y
      have h := hs (pair x 0) (pair y 0)
      simp only [inner_split,fst,snd,inner_zero_left,inner_zero_right,add_zero] at h
      exact h
    · intro x
      have h := hn (pair x 0)
      simp only [inner_split,fst,snd,inner_zero_left,add_zero] at h
      exact h
    · intro x
      have hw : controlled V U (pair x 0) = pair (V x) 0 := by
        change pair (V x) (U 0) = _
        rw [map_zero]
      have h := hc (pair x 0)
      rw [hw] at h
      exact congrArg (fun y : Joint H => y false) h
  have hR : ∃ τ, BranchState U τ ∧ RightBlock σ = (p:ℂ) • τ := by
    refine normalize_block b hp hu ?_ ?_ hr ?_
    · intro x y
      have h := hs (pair 0 x) (pair 0 y)
      simp only [inner_split,fst,snd,inner_zero_left,inner_zero_right,zero_add] at h
      exact h
    · intro x
      have h := hn (pair 0 x)
      simp only [inner_split,fst,snd,inner_zero_left,zero_add] at h
      exact h
    · intro x
      have hw : controlled V U (pair 0 x) = pair 0 (U x) := by
        change pair (V 0) (U x) = _
        rw [map_zero]
      have h := hc (pair 0 x)
      rw [hw] at h
      exact congrArg (fun y : Joint H => y true) h
  obtain ⟨ρ,hρ,hA⟩ := hL
  obtain ⟨τ,hτ,hB⟩ := hR
  exact ⟨ρ,τ,hρ,hτ,by rw [dataMargin,mix,hA,hB]⟩

theorem realize_program [CompleteSpace H] (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hρ : BranchState V ρ) (hτ : BranchState U τ) :
    ∃ σ, ProgramState b V U p σ ∧ dataMargin σ = mix p ρ τ := by
  let A := ((1-p:ℝ):ℂ) • ρ
  let B := (p:ℂ) • τ
  obtain ⟨hs,hn,ht⟩ := (density_iff b).mpr hρ.1
  obtain ⟨hs',hn',ht'⟩ := (density_iff b).mpr hτ.1
  refine ⟨diagJoint A B,⟨?_,?_,?_,?_,?_⟩,rfl⟩
  · intro x y
    change ⟪pair (A (x false)) (B (x true)),y⟫ = ⟪x,pair (A (y false)) (B (y true))⟫
    simp only [inner_split,fst,snd,A,B,ContinuousLinearMap.smul_apply,inner_smul_left,
      inner_smul_right,Complex.conj_ofReal,hs,hs']
  · intro x
    change 0 ≤ (⟪x,pair (A (x false)) (B (x true))⟫).re
    simp only [inner_split,fst,snd,A,B,ContinuousLinearMap.smul_apply,inner_smul_right,
      Complex.add_re,Complex.re_ofReal_mul]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp') (hn _)) (mul_nonneg hp (hn' _))
  · change HasSum (fun i => (⟪b i,A (b i)⟫).re) (1-p)
    simp only [A,ContinuousLinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul]
    simpa only [mul_one] using ht.mul_left (1-p)
  · change HasSum (fun i => (⟪b i,B (b i)⟫).re) p
    simp only [B,ContinuousLinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul]
    simpa only [mul_one] using ht'.mul_left p
  · intro x
    change pair (V (A (x false))) (U (B (x true))) =
      pair (A (V (x false))) (B (U (x true)))
    simp only [A,B,ContinuousLinearMap.smul_apply,map_smul,hρ.2,hτ.2]

theorem program_iff [CompleteSpace H]
    (hv : ∃ ρ, BranchState V ρ) (hu : ∃ τ, BranchState U τ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (D : H →L[ℂ] H) :
    (∃ σ, ProgramState b V U p σ ∧ dataMargin σ = D) ↔
      ∃ ρ τ, BranchState V ρ ∧ BranchState U τ ∧ D = mix p ρ τ := by
  constructor
  · rintro ⟨σ,hσ,rfl⟩
    exact compress_program b hv hu hp hp' hσ
  · rintro ⟨ρ,τ,hρ,hτ,rfl⟩
    exact realize_program b hp hp' hρ hτ

/-- Direct transfer to the optimization over normalized diagonal blocks
when the off gate is a scalar phase. -/
theorem joint_costs_eq [CompleteSpace H] {z : ℂ} (hV : ∀ x, V x = z • x)
    (hu : ∃ τ, BranchState U τ) (hp : 0 ≤ p) (hp' : p ≤ 1) (ψ : H) :
    {d : ℝ | ∃ σ, ProgramState b V U p σ ∧
      d = singularNorm (rankOne ψ - dataMargin σ)/2} =
    {d : ℝ | ∃ ρ τ : H →L[ℂ] H, NormalState ρ ∧ NormalState τ ∧
      (∀ x, U (τ x) = τ (U x)) ∧ d = singularNorm (rankOne ψ - mix p ρ τ)/2} := by
  have free {R : H →L[ℂ] H} (hr : NormalState R) : BranchState V R :=
    ⟨hr,fun x => by rw [hV,hV,map_smul]⟩
  have hv : ∃ ρ, BranchState V ρ := hu.imp fun _ ht => free ht.1
  ext d
  constructor
  · rintro ⟨σ,hσ,rfl⟩
    obtain ⟨ρ,τ,hρ,hτ,hm⟩ := compress_program b hv hu hp hp' hσ
    exact ⟨ρ,τ,hρ.1,hτ.1,hτ.2,by rw [hm]⟩
  · rintro ⟨ρ,τ,hρ,hτ,hc,rfl⟩
    obtain ⟨σ,hσ,hm⟩ := realize_program b hp hp' (free hρ) (U := U) (τ := τ) ⟨hτ,hc⟩
    exact ⟨σ,hσ,by rw [hm]⟩

#print axioms joint_costs_eq
#print axioms compress_program
#print axioms realize_program
#print axioms program_iff
end Detector.Marginal
