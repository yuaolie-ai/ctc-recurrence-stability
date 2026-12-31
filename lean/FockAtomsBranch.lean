import PhaseAtoms
import RelativeCostFock

/-! A simple first-order splitting gives two large atoms for the
unitary at the full period. Each atom refers to the whole phase
eigenspace, even if other energy levels have the same phase. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Marginal
open Detector.Return Detector.Resonant
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

theorem slope_phase_avoids {T r : ℝ} {E : ℝ → ℝ} (hT : 0 < T)
    (hr : r ≠ 0) (h : HasDerivAt E r 0) {u : ℂ} (hu : u ≠ 0) (z : ℂ) :
    ∀ᶠ c in 𝓝[≠] (0:ℝ), u * phase T (E c) ≠ z := by
  by_cases hz : u * phase T (E 0) = z
  · rw [← hz]
    have dh : ∀ᶠ c in 𝓝[≠] (0:ℝ), phase T (E c) ≠ phase T (E 0) := by
      rcases lt_or_gt_of_ne hr with hneg | hpos
      · have hs : Tendsto (fun c => (E 0 - E c)/c) (𝓝[≠] (0:ℝ)) (𝓝 (-r)) := by
          simpa only [zero_add,neg_sub,smul_eq_mul,div_eq_inv_mul,← mul_neg] using
            h.tendsto_slope_zero.neg
        exact (eventually_phase_ne hT (neg_pos.mpr hneg)
          (E₁ := fun _ => E 0) (E₂ := E) hs).mono fun _ he => he.symm
      have hs : Tendsto (fun c => (E c - E 0)/c) (𝓝[≠] (0:ℝ)) (𝓝 r) := by
        simpa only [zero_add,smul_eq_mul,div_eq_inv_mul] using h.tendsto_slope_zero
      exact eventually_phase_ne hT hpos (E₁ := E) (E₂ := fun _ => E 0) hs
    exact dh.mono fun _ he heq => he (mul_left_cancel₀ hu heq)
  have hc : Continuous (fun x => u * phase T x) := by
    unfold phase
    fun_prop
  have ht := ((hc.tendsto _).comp h.continuousAt.tendsto).mono_left
    (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  exact ht.eventually (eventually_ne_nhds hz)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ψ β : H} {U W : ℝ → H ≃ₗᵢ[ℂ] H} {T r : ℝ} {κ u : ℂ}

theorem atom_overlap {V : H ≃ₗᵢ[ℂ] H} {x : H} {z : ℂ}
    (hn : ‖x‖ = 1) (hx : V x = z • x) :
    ‖⟪x,ψ⟫‖ ≤ atom V ψ z := by
  rw [(eigPart_spec V ψ z).2 x hx,atom]
  simpa only [hn,one_mul] using norm_inner_le_norm (𝕜 := ℂ) x (eigPart V ψ z)

theorem branch_atoms (hT : 0 < T) (hr : 0 < r) (hk : κ ≠ 0) (hu : u ≠ 0)
    (hψ : ‖ψ‖ = 1) (hβ : ‖β‖ = 1) (hp : ⟪ψ,β⟫ = 0)
    (hc : Continuation T κ (block r ψ β) W) (hU : ∀ c x, U c x = u • W c x) (z : ℂ)
    {δ : ℝ} (hd : δ < (Real.sqrt 2)⁻¹) :
    ∀ᶠ c in 𝓝[≠] (0:ℝ), ∃ i j, i ≠ j ∧ δ < atom (U c) ψ i ∧ δ < atom (U c) ψ j ∧
      i ≠ z ∧ j ≠ z := by
  obtain ⟨_,hc⟩ := hc
  obtain ⟨hn,hm,_⟩ := orthonormal_pair hψ hβ hp
  obtain ⟨ep,em⟩ := eigen_pair r hψ hβ hp
  obtain ⟨E₁,a,v,h₁,d₁,ha,da,fa⟩ := hc r _ hr.ne' hn ep
    (fun _ h => simple_plus hψ hβ hp hr h)
  obtain ⟨E₂,b,w,h₂,d₂,hb,db,fb⟩ := hc (-r) _ (neg_ne_zero.mpr hr.ne') hm
    (by rw [Complex.ofReal_neg]; exact em)
    (fun _ h => simple_minus hψ hβ hp hr (by rw [Complex.ofReal_neg] at h; exact h))
  have h₀ := h₁.trans h₂.symm
  have hs : Tendsto (fun c => (E₁ c - E₂ c)/c) (𝓝[≠] (0:ℝ)) (𝓝 (r - -r)) := by
    simpa only [zero_add,h₀,sub_self,sub_zero,smul_eq_mul,div_eq_inv_mul] using
      (d₁.sub d₂).tendsto_slope_zero
  have hba : ⟪β,ψ⟫ = 0 := by rw [← inner_conj_symm,hp,map_zero]
  have hl {g : ℝ → H} (h : ContinuousAt g 0) (h₀ : ‖⟪g 0,ψ⟫‖ = (Real.sqrt 2)⁻¹) :
      ∀ᶠ c in 𝓝[≠] (0:ℝ), δ < ‖⟪g c,ψ⟫‖ := by
    have ht : ContinuousAt (fun c => ‖⟪g c,ψ⟫‖) 0 := (h.inner continuousAt_const).norm
    exact (ht.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt (h₀.symm ▸ hd)
  have hpa := hl da.continuousAt (by
    rw [ha,plus,inner_smul_left,inner_add_left,hba,inner_self_eq_norm_sq_to_K,hψ]
    simp [Real.sqrt_nonneg])
  have hpb := hl db.continuousAt (by
    rw [hb,minus,inner_smul_left,inner_sub_left,hba,inner_self_eq_norm_sq_to_K,hψ]
    simp [Real.sqrt_nonneg])
  have huk := mul_ne_zero hu hk
  filter_upwards [fa,fb,hpa,hpb,eventually_phase_ne hT (by linarith : 0 < r - -r) hs,
    slope_phase_avoids hT hr.ne' d₁ huk z,
    slope_phase_avoids hT (neg_ne_zero.mpr hr.ne') d₂ huk z] with c aa bb hca hcb hne ha' hb'
  refine ⟨_,_,?_,?_,?_,ha',hb'⟩
  · exact fun heq => hne (mul_left_cancel₀ huk heq)
  · exact hca.trans_le (atom_overlap aa.1 (by rw [hU,aa.2,smul_smul,← mul_assoc]))
  exact hcb.trans_le (atom_overlap bb.1 (by rw [hU,bb.2,smul_smul,← mul_assoc]))

#print axioms slope_phase_avoids
#print axioms atom_overlap
#print axioms branch_atoms
end Detector.Marginal
