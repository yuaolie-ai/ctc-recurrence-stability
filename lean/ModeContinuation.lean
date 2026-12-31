import TwoLimits

/-! Lifting the two explicit detuning branches to the spectral continuation
property of the original detector. Unit multipliers of either eigenmode are
allowed and the free common phase is restored by an energy shift. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Branch

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H]

def Mode (T s : ℝ) (x : H) (W : ℝ → H ≃ₗᵢ[ℂ] H) : Prop :=
  ∃ (E : ℝ → ℝ) (a : ℝ → H) (v : H), E 0 = 0 ∧ HasDerivAt E s 0 ∧
    a 0 = x ∧ HasDerivAt a v 0 ∧
    ∀ᶠ c in 𝓝[≠] (0:ℝ), ‖a c‖ = 1 ∧ W c (a c) = Detector.Return.phase T (E c) • a c

private theorem shifted_phase {T : ℝ} (hT : 0 < T) (q : ℕ) (E : ℝ) :
    (-1:ℂ)^q * Return.phase T (E + Real.pi*q/T) = Return.phase T E := by
  have hp : Complex.exp ((q : ℂ) * (Real.pi * Complex.I)) = (-1:ℂ)^q := by
    rw [Complex.exp_nat_mul,Complex.exp_pi_mul_I]
  have ht : (T:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  unfold Return.phase
  rw [← hp,← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

theorem mode_rescale [SMulCommClass ℝ ℂ H] {x : H} {T r : ℝ}
    {W : ℝ → H ≃ₗᵢ[ℂ] H} (t : ℂ) (ht : ‖t‖ = 1) (h : Mode T r x W) :
    Mode T r (t • x) W := by
  obtain ⟨E,a,v,h₁,h₂,h₃,h₄,h₅⟩ := h
  refine ⟨E,(fun c => t • a c), t • v,h₁,h₂,by simp only [h₃],h₄.const_smul t,?_⟩
  filter_upwards [h₅] with c hc
  simp only [norm_smul,ht,hc.1,mul_one,map_smul,hc.2,smul_comm t,and_self]

theorem continuation_of_modes [SMulCommClass ℝ ℂ H] {x y : H} {T r : ℝ}
    {W : ℝ → H ≃ₗᵢ[ℂ] H} (hT : 0 < T) (q : ℕ) (hr : 0 < r)
    (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (ho : ⟪x,y⟫ = 0)
    (hp : Mode T r (Resonant.plus x y) W) (hm : Mode T (-r) (Resonant.minus x y) W) :
    Detector.Return.Continuation T ((-1:ℂ)^q) (Resonant.block r x y) W := by
  refine ⟨Real.pi*q/T,?_⟩
  intro s z hs nz hz _
  have ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [nz]; norm_num)
  have hmode : Mode T s z W := by
    obtain ⟨hp',hm',_⟩ := Resonant.orthonormal_pair nx ny ho
    rcases Resonant.nonzero_eigenvalue nx ny ho hr (Complex.ofReal_ne_zero.mpr hs) ne hz
      with h|h
    · have he := Complex.ofReal_injective h
      subst s
      obtain ⟨t,ht⟩ := Resonant.simple_plus nx ny ho hr hz
      rw [ht] at nz ⊢
      rw [norm_smul,hp',mul_one] at nz
      exact mode_rescale t nz hp
    · rw [← Complex.ofReal_neg] at h
      have he := Complex.ofReal_injective h
      subst s
      rw [Complex.ofReal_neg] at hz
      obtain ⟨t,ht⟩ := Resonant.simple_minus nx ny ho hr hz
      rw [ht] at nz ⊢
      rw [norm_smul,hm',mul_one] at nz
      exact mode_rescale t nz hm
  obtain ⟨E,a,v,h₁,h₂,h₃,h₄,h₅⟩ := hmode
  refine ⟨(fun c => E c + Real.pi*q/T),a,v,by simp only [h₁,zero_add],
    h₂.add_const _,h₃,h₄,?_⟩
  filter_upwards [h₅] with c hc
  rw [shifted_phase hT]
  exact hc

#print axioms mode_rescale
#print axioms continuation_of_modes
end Detector.Branch
end
