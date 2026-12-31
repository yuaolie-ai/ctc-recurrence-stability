import GeneralInstability
import PhaseGap

/-! Exact one-period eigenphases when the interaction-picture generator
acts by a constant on a vector. No hypothesis on its other eigenspaces. -/
open Filter Topology Detector.Return Detector.Instability Detector.Resonant
open scoped ComplexInnerProductSpace
set_option maxHeartbeats 1200000
noncomputable section
namespace Detector.General
variable {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem Family.step_eigen (B : Family H P) (p : P) (x : H) (r : ℝ)
    (he : ∀ t, rotating B.G (B.J p) t x = (r:ℂ) • x) :
    B.step p x = Complex.exp ((-Complex.I * (r:ℂ)) * B.T) • x := by
  let W := rotating B.G (B.J p)
  let L := fun t => (-Complex.I * ((1:ℝ):ℂ)) • W t
  have hs (t : ℝ) (y : H) : ⟪y,L t y⟫ + ⟪L t y,y⟫ = 0 := by
    have h : ⟪y,W t y⟫ = ⟪W t y,y⟫ := rotating_symm B.G (B.J p) (B.hs p) t y y
    simp only [L,ContinuousLinearMap.smul_apply,Complex.ofReal_one,mul_one,
      inner_smul_left,inner_smul_right,h,map_neg,Complex.conj_I]
    ring
  have hc : ∀ y, Continuous (fun t => L t y) :=
    fun y => continuous_const.smul (rotating_strong B.G B.hc (B.J p) y)
  obtain ⟨f,h0,hT,hd,_⟩ := orbit_from_sum hc
    ⟨_,interaction_bound (rotating_bound B.G (B.J p)) 1⟩ hs (B.ray_sum p 1) x
  let z := -Complex.I * (r:ℂ)
  let g := fun t : ℝ => Complex.exp (z * t) • x
  have hg (t : ℝ) : HasDerivAt g (L t (g t)) t := by
    have hid : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 t := by
      simpa using (hasDerivAt_id' t).ofReal_comp
    convert ((hid.const_mul z).cexp.smul_const x) using 1
    simp only [L,W,g,ContinuousLinearMap.smul_apply,map_smul,he,smul_smul,
      Complex.ofReal_one,mul_one,z]
  have eq := skew_norm_const B.hT L (fun t _ => hs t) (fun t => f t - g t)
    (fun t _ => by rw [map_sub]; exact ((hd t).sub (hg t)).hasDerivWithinAt)
  have hg0 : g 0 = x := by simp [g]
  dsimp only at eq
  rw [h0,hg0,sub_self,norm_zero,norm_eq_zero,sub_eq_zero,hT] at eq
  exact eq

theorem phase_diff_near_zero :
    ∀ᶠ (s : ℝ) in 𝓝[≠] (0:ℝ), Complex.exp (-Complex.I * (s:ℂ)) ≠ 1 := by
  have h : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).ofReal_comp
  exact (h.const_mul (-Complex.I)).cexp.eventually_ne (c := 1) (by simp)

theorem split_gap {κ : Type*} (basis : HilbertBasis κ ℂ H) {x y : H}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x,y⟫ = 0)
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (phase : ℝ → ℂ) (δ : ℝ → ℝ)
    (hz : ∀ c, phase c ≠ 0)
    (hu : ∀ c, U c x = phase c • x)
    (hv : ∀ c, U c y = (phase c * Complex.exp (-Complex.I * (δ c:ℂ))) • y)
    (ht : Tendsto δ (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℝ))) :
    ∀ᶠ c in 𝓝[≠] (0:ℝ), singularGap basis (plus x y) (U c) = 1/2 ∧
      ¬ ∃ z : ℂ, ∀ v, U c v = z • v := by
  filter_upwards [ht.eventually phase_diff_near_zero] with c hc
  have h : phase c ≠ phase c * Complex.exp (-Complex.I * (δ c:ℂ)) :=
    fun e => hc (mul_left_cancel₀ (hz c) (e.symm.trans (mul_one _).symm))
  refine ⟨phase_gap basis hx hy hxy (hu c) (hv c) h,?_⟩
  rintro ⟨z,hz'⟩
  have hx' : x ≠ 0 := by intro he; simp [he] at hx
  have hy' : y ≠ 0 := by intro he; simp [he] at hy
  exact h (((smul_left_injective ℂ hx') ((hu c).symm.trans (hz' x))).trans
    ((smul_left_injective ℂ hy') ((hv c).symm.trans (hz' y))).symm)

#print axioms Family.step_eigen
#print axioms phase_diff_near_zero
#print axioms split_gap
end Detector.General
