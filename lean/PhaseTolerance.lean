import PhaseToleranceState

/-! Finite-tolerance preparation cost and a minimizing density.
The phase separation is either half the chord or the absolute half-angle sine.
The two limiting procedures are included, with the zero-separation branch explicit. -/
open scoped ComplexInnerProductSpace ComplexConjugate
open Topology Filter
noncomputable section
namespace Detector.Tolerance
open Detector.Return Detector.Trial Detector.Marginal Detector.Resonant
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {x y : H} {z w : ℂ} {U : H ≃ₗᵢ[ℂ] H} {σ : H →L[ℂ] H}
set_option maxHeartbeats 1000000

def price (s ε : ℝ) : ℝ := if 0 < s then max (1 - ε/s) 0 / 2 else 0
def retained (s ε : ℝ) : ℝ := if 0 < s then min (ε/s) 1 else 1

def admissibleCosts (ψ : H) (U : H ≃ₗᵢ[ℂ] H) (ε : ℝ) : Set ℝ :=
  {d | ∃ ρ, NormalState ρ ∧ residual U ρ ≤ ε ∧ d = singularNorm (rankOne ψ - ρ)/2}

theorem chord (α β : ℝ) :
    ‖Complex.exp ((α:ℂ)*Complex.I) * conj (Complex.exp ((β:ℂ)*Complex.I)) - 1‖/2 =
      |Real.sin ((α-β)/2)| := by
  let a := (α-β)/2
  have h : (α:ℂ)*Complex.I + conj ((β:ℂ)*Complex.I) =
      (a:ℂ)*Complex.I + (a:ℂ)*Complex.I := by
    simp only [a,map_mul,Complex.conj_ofReal,Complex.conj_I,
      Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_ofNat]
    ring
  let p := (a:ℂ)*Complex.I
  have hs : Complex.exp p - Complex.exp (-p) = 2 * (Real.sin a:ℂ) * Complex.I := by
    rw [show -p = -(a:ℂ)*Complex.I by rw [neg_mul],show p = (a:ℂ)*Complex.I from rfl,
      Complex.exp_mul_I, Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_sin]
    ring
  have hi : Complex.exp (p+p) - 1 = Complex.exp p * (2 * (Real.sin a:ℂ) * Complex.I) := by
    rw [← hs,mul_sub,← Complex.exp_add,← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  rw [← Complex.exp_conj,← Complex.exp_add,h,hi,norm_mul,Complex.norm_exp_ofReal_mul_I,
    one_mul,norm_mul,norm_mul,Complex.norm_I,Complex.norm_ofNat,mul_one,Complex.norm_real,
    Real.norm_eq_abs,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

variable {s ε : ℝ}

theorem retained_laws (hs : 0 ≤ s) (he : 0 ≤ ε) :
    0 ≤ retained s ε ∧ retained s ε ≤ 1 ∧ s * retained s ε ≤ ε ∧
    (1 - retained s ε)/2 = price s ε := by
  unfold retained price
  split_ifs with hp
  · have hl := div_nonneg he hp.le
    refine ⟨le_min hl zero_le_one,min_le_right _ _,?_,?_⟩
    · rw [mul_comm]
      exact (le_div_iff₀ hp).mp (min_le_left _ _)
    · rcases le_total (ε/s) 1 with h|h
      · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h)]
      · rw [min_eq_right h,max_eq_right (sub_nonpos.mpr h),sub_self]
  · have hz := le_antisymm (le_of_not_gt hp) hs
    simp [hz,he]

theorem price_bound {m d : ℝ} (hd : 0 ≤ d) (hb : 1/2-m ≤ d)
    (hr : 2*s*m ≤ ε) : price s ε ≤ d := by
  unfold price
  split_ifs with hp
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),max_le_iff]
    have h : 2*m ≤ ε/s := (le_div_iff₀ hp).mpr (by linarith)
    constructor <;> linarith
  · exact hd

variable [CompleteSpace H]

theorem price_lower (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x,y⟫ = 0)
    (hux : U x = z • x) (huy : U y = w • y)
    (hσ : NormalState σ) (hε : residual U σ ≤ ε) :
    price (‖z * conj w - 1‖/2) ε ≤ singularNorm (rankOne (plus x y) - σ)/2 := by
  have hr := (residual_lower hx hy hxy hux huy hσ).trans hε
  apply price_bound _ (cost_lower hx hy hxy hσ)
  · rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  · have hl := diff_lower hx hy hxy (normal_pure (orthonormal_pair hx hy hxy).1) hσ
    exact (norm_nonneg _).trans hl

/-- The optimizer is an explicit convex combination. No condition of
commutation is imposed beyond the stated bound on its residual. -/
theorem attainable_price (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x,y⟫ = 0)
    (hux : U x = z • x) (huy : U y = w • y) (he : 0 ≤ ε) :
    let s := ‖z * conj w - 1‖/2
    let ρ := blend x y (retained s ε)
    NormalState ρ ∧ residual U ρ ≤ ε ∧
    singularNorm (rankOne (plus x y) - ρ)/2 = price s ε := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := retained_laws
    (show 0 ≤ ‖z * conj w - 1‖/2 by positivity) he
  obtain ⟨hn,hr,hd⟩ := blend_laws hx hy hxy hux huy h₀ h₁
  exact ⟨hn,hr.le.trans h₂,hd.trans h₃⟩

theorem sharp_price (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x,y⟫ = 0)
    (hux : U x = z • x) (huy : U y = w • y) (he : 0 ≤ ε) :
    IsLeast (admissibleCosts (plus x y) U ε) (price (‖z * conj w - 1‖/2) ε) := by
  obtain ⟨hn,hr,hd⟩ := attainable_price hx hy hxy hux huy he
  refine ⟨⟨_,hn,hr,hd.symm⟩,?_⟩
  rintro _ ⟨σ,hσ,hε,rfl⟩
  exact price_lower hx hy hxy hux huy hσ hε

/-- Exact cost theorem for all normal density operators and all nonnegative
tolerances, including coincident phases and residual zero. -/
theorem exact_tolerance {α β : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x,y⟫ = 0)
    (hux : U x = Complex.exp ((α:ℂ)*Complex.I) • x)
    (huy : U y = Complex.exp ((β:ℂ)*Complex.I) • y) (he : 0 ≤ ε) :
    let s := |Real.sin ((α-β)/2)|
    let L := if 0 < s then max (1-ε/s) 0 / 2 else 0
    sInf (admissibleCosts (plus x y) U ε) = L ∧
      IsLeast (admissibleCosts (plus x y) U ε) L ∧
      NormalState (blend x y (retained s ε)) ∧
      residual U (blend x y (retained s ε)) ≤ ε ∧
      singularNorm (rankOne (plus x y) - blend x y (retained s ε))/2 = L := by
  have h := sharp_price hx hy hxy hux huy he
  have ht := attainable_price hx hy hxy hux huy he
  dsimp only at ht
  rw [chord] at h ht
  exact ⟨h.csInf_eq,h,ht⟩

theorem target_residual {α β : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x,y⟫ = 0)
    (hux : U x = Complex.exp ((α:ℂ)*Complex.I) • x)
    (huy : U y = Complex.exp ((β:ℂ)*Complex.I) • y) :
    residual U (rankOne (plus x y)) = |Real.sin ((α-β)/2)| := by
  have hr := (blend_laws hx hy hxy hux huy zero_le_one le_rfl).2.1
  rw [chord,mul_one] at hr
  simpa [blend,mix] using hr

theorem cost_small_tolerance (hs : 0 < s) :
    Tendsto (fun t => price s t) (𝓝[>] 0) (𝓝 (1/2)) := by
  have hc : Continuous (fun t => price s t) := by
    simp only [price,if_pos hs]
    fun_prop
  have h := hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0:ℝ))
    (s := Set.Ioi 0))
  simpa [price,hs] using h

theorem cost_small_phase (he : 0 < ε) :
    Tendsto (fun s => price s ε) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds he)] with u h₀ h₁
  have hu : 0 < u := h₀
  have he' : u < ε := h₁
  have h : 1 ≤ ε/u := (one_le_div hu).mpr he'.le
  simp [price,hu,max_eq_right (sub_nonpos.mpr h)]

#print axioms chord
#print axioms price_lower
#print axioms attainable_price
#print axioms sharp_price
#print axioms exact_tolerance
#print axioms target_residual
#print axioms cost_small_tolerance
#print axioms cost_small_phase
end Detector.Tolerance
