import ReadingTrace
import ReadingBridge
import ReadingDynamics
import ReadingSpectrum
import PaperOneSpectral

open scoped ComplexInnerProductSpace ComplexConjugate
open Detector Detector.Return Detector.Trial Detector.Resonant Detector.Tolerance Detector.Spectral
open Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
namespace Detector.Reading
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {x y : H} {U : H ≃ₗᵢ[ℂ] H}


open Detector.Generator Detector.General Detector.Marginal

/-- Both product-rule terms on the common graph, identified with the
all-vector derivative. Here d + J p u is the action of H_p on u. -/
theorem graph_derivative {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : H → H → Prop} {G : P → ℝ → H ≃ₗᵢ[ℂ] H} {J : P →L[ℝ] (H →L[ℂ] H)}
    (hd : Dense {x | ∃ y, K x y})
    (hG : ∀ p, Autonomous (fun x y => K x (y - J p x)) (G p))
    (p v : P) (s t : ℝ) (hx : K x y) :
    let q := p+s • v
    let u := G q t x
    let A := (G p t).symm
    ∃ d, K u d ∧ HasDerivAt (fun r => (G p r).symm (G q r x))
      (Complex.I • A (d + J p u) - Complex.I • A (d + J q u)) t ∧
      Complex.I • A (d + J p u) - Complex.I • A (d + J q u) =
        (-Complex.I * (s:ℂ)) • rotating (G p) (J v) t (A u) := by
  intro q u A
  let d := G q t (y + J q x) - J q u
  have hk : K u d :=
    ((hG q).domain (y := y + J q x) (x := x) (by simpa only [add_sub_cancel_right]) t).1
  have he : d + J q u = d + J p u + s • J v u := by
    simp only [q,map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      add_assoc]
  have hc := cancel_terms (J v) A u (d + J p u) s
  rw [← he] at hc
  have hrot : rotating (G p) (J v) t (A u) = A (J v u) := by
    simp only [rotating_apply,A,LinearIsometryEquiv.apply_symm_apply]
  refine ⟨d,hk,?_,hc.trans (congrArg _ hrot.symm)⟩
  rw [hc,← hrot]
  exact interaction_derivative hd hG p v s t x

/-- The operational lower bound for the actual infimum, provided the feasible
set is nonempty. This qualifier matters since real sInf is total in Lean. -/
theorem detour_price [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) (hx : ‖x‖ = 1) (ε : ℝ)
    (hne : (admissibleCosts x U ε).Nonempty) :
    max (Tolerance.residual U (rankOne x) - ε) 0 / 2 ≤ sInf (admissibleCosts x U ε) := by
  apply le_csInf hne
  rintro _ ⟨σ,hs,he,rfl⟩
  have hh := (detour U hx hs).1.trans_eq (detour U hx hs).2
  have hn : 0 ≤ D (rankOne x) σ := by
    have hl := test_le x σ 0 (by simp)
    rw [D,singular_distance hx hs]
    linarith [(abs_nonneg _).trans hl]
  change _ ≤ D (rankOne x) σ
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),max_le_iff]
  constructor <;> linarith

/-- Bound every competitor by the permitted disk, including populations
outside the two distinguished modes. -/
theorem feasible_disk [CompleteSpace H] {σ : H →L[ℂ] H} {a b ε : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ho : ⟪x,y⟫ = 0)
    (hA : U x = ph a • x) (hB : U y = ph b • y)
    (hs : NormalState σ) (he : Tolerance.residual U σ ≤ ε)
    (hp : 0 < |Real.sin ((a-b)/2)|) :
    ‖⟪x,σ y⟫‖ ≤ ε / (2 * |Real.sin ((a-b)/2)|) ∧
    ‖(1/2:ℂ) - ⟪x,σ y⟫‖ ≤ D (rankOne (plus x y)) σ := by
  constructor
  · have hh := (residual_lower hx hy ho hA hB hs).trans he
    have hc : ‖ph a * conj (ph b) - 1‖/2 = |Real.sin ((a-b)/2)| := chord a b
    rw [le_div_iff₀ (by positivity),mul_comm,← hc,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact hh
  · have hd := diff_lower hx hy ho (normal_pure (orthonormal_pair hx hy ho).1) hs
    rwa [(input_block hx hy ho).2.1] at hd
end Detector.Reading

namespace Detector.Boson.Weyl
open Detector.FieldCuts Detector.Reading

/-- A concrete joint vacuum target witnesses every failure of all-state
recurrence, with the exact cost over the entire spin-field Hilbert space. -/
theorem vacuum_test {T : ℝ} (hT : 0<T) (g : Coeff Shell.Labels)
    {ω : ℝ} {q : ℕ} (hw : ω*T = 2*Real.pi*q) (l m u : ℝ) :
    let U := spinFlow hT g ω l m u T
    let z : F := ket 0
    let ψ := plus (pair z 0) (pair 0 z)
    let s := |Real.sin (T*(u-2*S T g*m*l))|
    Tolerance.residual U (rankOne ψ) = s ∧
    (s = 0 ↔ ∃ c : ℂ, ∀ x, U x = c • x) ∧
    sInf (admissibleCosts ψ U 0) = (if s=0 then 0 else 1/2) ∧
    ∀ ε : ℝ, 0 ≤ ε → (sInf (admissibleCosts ψ U ε) = 0 ↔ s ≤ ε) := by
  intro U z ψ s
  have h (ε : ℝ) (he : 0 ≤ ε) := spin_readout hT g hw l m u z (ket_norm _) ε he
  have ho : 0 ≤ s := abs_nonneg _
  have hl (ε : ℝ) (he : 0 ≤ ε) : sInf (admissibleCosts ψ U ε) = price s ε :=
    (h ε he).2.2.csInf_eq
  refine ⟨(h 0 le_rfl).2.1,?_,?_,?_⟩
  · dsimp only [s,U]
    rw [abs_eq_zero,Real.sin_eq_zero_iff,spin_scalar_iff hT g hw]
    apply exists_congr
    intro n
    rw [mul_comm,eq_comm]
  · rw [hl 0 le_rfl]
    by_cases hs : s=0
    · simp [hs,price]
    · have hp : 0<s := lt_of_le_of_ne ho (Ne.symm hs)
      simp [price,hp,hs]
  · intro ε he
    rw [hl ε he]
    rcases ho.eq_or_lt with hz|hp
    · simp [← hz,price,he]
    rw [price,if_pos hp,div_eq_zero_iff]
    have heq : max (1 - ε/s) 0 = 0 ↔ 1 ≤ ε/s := by
      constructor
      · intro ht
        linarith [le_max_left (1-ε/s) (0:ℝ)]
      · intro ht
        exact max_eq_right (by linarith)
    rw [heq,le_div_iff₀ hp,one_mul]
    norm_num

end Detector.Boson.Weyl

#print axioms Detector.Reading.graph_derivative
#print axioms Detector.Reading.detour_price
#print axioms Detector.Reading.feasible_disk
#print axioms Detector.Boson.Weyl.vacuum_test
