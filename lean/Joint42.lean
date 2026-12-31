import Theorem41
import Theorem42
import PhaseSplit
import ResonantBlock
import ProjectionDistance

open Filter Topology Asymptotics
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Return

theorem zero_dyson {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedSpace ℝ H] {B T : ℝ} (D : ParticleData H B) (hB : B = 0)
    {W : H ≃ₗᵢ[ℂ] H} (h : D.IsEvolution T W) (v : H) : W v = v := by
  subst B
  have hz (M : ℕ) (s : ℝ) (x : H) : D.C M s x = 0 := by
    rw [D.compress]
    have hh := D.growth M s (D.P M x) (by simpa using D.nested M M x)
    rw [zero_mul,zero_mul,norm_le_zero_iff] at hh
    rw [hh,map_zero]
  obtain ⟨V,hV,_,hlim,_⟩ := h.cutoffs
  have hid (M : ℕ) : V M v = v := by
    apply (hV M v).unique
    convert hasSum_ite_eq (0:ℕ) v using 1
    funext k
    cases k with
    | zero => simp [dysonCoeff]
    | succ k => simp [dysonCoeff,hz]
  exact tendsto_nhds_unique (hlim v) (by simp [hid])


/-- The analytic input from the autonomous Hamiltonian argument in the paper.
No state distances, fixed-state conclusions or estimates on such states occur here. -/
def Branches {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H]
    (T r : ℝ) (κ : ℂ) (ψ : H) (W : ℝ → H ≃ₗᵢ[ℂ] H) : Prop :=
  ∃ (a b : ℝ → H) (E₁ E₂ : ℝ → ℝ) (v : H),
    HasDerivAt E₁ r 0 ∧ HasDerivAt E₂ (-r) 0 ∧ E₁ 0 = E₂ 0 ∧
    HasDerivAt (fun c => a c + b c) v 0 ∧ a 0 + b 0 = (Real.sqrt 2 : ℂ) • ψ ∧
    ∀ᶠ c in 𝓝[≠] (0:ℝ), ‖a c‖ = 1 ∧ ‖b c‖ = 1 ∧ ⟪a c,b c⟫ = 0 ∧
      W c (a c) = (κ * phase T (E₁ c)) • a c ∧
      W c (b c) = (κ * phase T (E₂ c)) • b c

/-- Spectral continuation for the simple nonzero directions of the compressed
perturbation. The paper derives this input by graph-norm perturbation theory
on the coupled modes. It is a hypothesis, not an axiom of this development. -/
def Continuation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedSpace ℝ H] (T : ℝ) (κ : ℂ) (B : H →L[ℂ] H) (W : ℝ → H ≃ₗᵢ[ℂ] H) : Prop :=
  ∃ E₀ : ℝ, ∀ (s : ℝ) (x : H), s ≠ 0 → ‖x‖ = 1 → B x = (s:ℂ) • x →
    (∀ y, B y = (s:ℂ) • y → ∃ t : ℂ, y = t • x) →
    ∃ (E : ℝ → ℝ) (a : ℝ → H) (v : H), E 0 = E₀ ∧ HasDerivAt E s 0 ∧
      a 0 = x ∧ HasDerivAt a v 0 ∧
      ∀ᶠ c in 𝓝[≠] (0:ℝ), ‖a c‖ = 1 ∧ W c (a c) = (κ * phase T (E c)) • a c

open Resonant in
theorem branches_of_block {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedSpace ℝ H] {T r : ℝ} {κ : ℂ} {ψ β : H} {W : ℝ → H ≃ₗᵢ[ℂ] H}
    (hT : 0 < T) (hr : 0 < r) (hk : κ ≠ 0) (hψ : ‖ψ‖ = 1) (hβ : ‖β‖ = 1)
    (hp : ⟪ψ,β⟫ = 0) (hc : Continuation T κ (block r ψ β) W) :
    Branches T r κ ψ W := by
  obtain ⟨_,hc⟩ := hc
  obtain ⟨hn,hm,_⟩ := orthonormal_pair hψ hβ hp
  obtain ⟨ep,em⟩ := eigen_pair r hψ hβ hp
  obtain ⟨E₁,a,v,h₁,d₁,ha,da,fa⟩ := hc r _ hr.ne' hn ep
    (fun _ h => simple_plus hψ hβ hp hr h)
  obtain ⟨E₂,b,w,h₂,d₂,hb,db,fb⟩ := hc (-r) _ (neg_ne_zero.mpr hr.ne') hm
    (by rw [Complex.ofReal_neg]; exact em)
    (fun _ h => simple_minus hψ hβ hp hr (by rw [Complex.ofReal_neg] at h; exact h))
  have h₀ := h₁.trans h₂.symm
  refine ⟨a,b,E₁,E₂,v+w,d₁,d₂,h₀,da.add db,?_,?_⟩
  · rw [ha,hb,aligned_sum]
  have hs : Tendsto (fun c => (E₁ c - E₂ c) / c) (𝓝[≠] (0:ℝ)) (𝓝 (r - -r)) := by
    simpa only [zero_add, h₀, sub_self, sub_zero,smul_eq_mul,div_eq_inv_mul] using
      (d₁.sub d₂).tendsto_slope_zero
  filter_upwards [fa,fb,eventually_phase_ne hT (by linarith : 0 < r - -r) hs]
    with c a' b' hne
  exact ⟨a'.1,b'.1,PhaseWitness.cross_zero (σ := ContinuousLinearMap.id ℂ H)
    a'.1 a'.2 b'.2 (fun h => hne (mul_left_cancel₀ hk h)) (fun _ => rfl),a'.2,b'.2⟩

theorem split_of_branches {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedSpace ℝ H] {T r : ℝ} {κ : ℂ} {ψ : H} {W : ℝ → H ≃ₗᵢ[ℂ] H}
    (hT : 0 < T) (hr : 0 < r) (hk : κ ≠ 0)
    (h : Branches T r κ ψ W) : SplitPair ψ W := by
  obtain ⟨a,b,E₁,E₂,v,h₁,h₂,h₀,hv,hψ,he⟩ := h
  have hs : Tendsto (fun c => (E₁ c - E₂ c) / c) (𝓝[≠] (0:ℝ)) (𝓝 (r - -r)) := by
    simpa only [zero_add, h₀, sub_self, sub_zero,smul_eq_mul,div_eq_inv_mul] using
      (h₁.sub h₂).tendsto_slope_zero
  have hp := eventually_phase_ne hT (by linarith : 0 < r - -r) hs
  have hlt := hv.tendsto_slope_zero.norm.eventually_lt_const
    (by linarith : ‖v‖ < ‖v‖ + 1)
  refine ⟨‖v‖ + 1,?_⟩
  filter_upwards [he,hp,hlt,self_mem_nhdsWithin] with c hc hne ht hcz
  obtain ⟨ha,hb,hab,hua,hub⟩ := hc
  refine ⟨a c,b c,_,_,ha,hb,hab,hua,hub,fun h => hne (mul_left_cancel₀ hk h),?_⟩
  have hpos : 0 < |c| := abs_pos.mpr (by exact hcz)
  simp only [zero_add,hψ,norm_smul,norm_inv,Real.norm_eq_abs,← div_eq_inv_mul] at ht
  exact ((div_lt_iff₀ hpos).mp ht).le

theorem theorem42 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedSpace ℝ H] {T r : ℝ} {κ : ℂ} {ψ : H} {W : ℝ → H ≃ₗᵢ[ℂ] H}
    (hT : 0 < T) (hr : 0 < r) (hk : κ ≠ 0) (hψ : ‖ψ‖ = 1)
    (hzero : ∀ v, W 0 v = v) (h : Branches T r κ ψ W) :
    gap ψ (W 0) = 0 ∧ GapLaw ψ W :=
  ⟨gap_zero hψ hzero, theorem42_pair hψ (split_of_branches hT hr hk h)⟩

#print axioms zero_dyson
#print axioms branches_of_block
#print axioms split_of_branches
#print axioms theorem42
end Detector.Return

namespace Detector.Boson.Smear
open Detector.Return
/-- Joint model specialization. Existence and uniqueness of the cut propagator
and its free value do not assume spectral branches. Only the final conditional
law uses the local differentiable eigenbranch input. -/
theorem theorem41_and_42 {T a : ℝ} {q : ℕ} (p : Smear a)
    (hT : 0 < T) (hq : 0 < q) (ha : 0 < a) (haq : a < T/(4*q)) :
    let d := p.modes hT referenceAxis_unit
    let ψ := (d.field.probe 0 q).e
    let cutoff := ParticleData.Probe.radius (2*d.G*T) (Real.sqrt (T^2*d.weight q))
    ∃ W : ℝ → (Joint F ≃ₗᵢ[ℂ] Joint F),
      (∀ c, (d.field.particle c q).IsEvolution T (W c)) ∧
      (∀ c V, (d.field.particle c q).IsEvolution T V → V = W c) ∧
      (∀ c, c ≠ 0 → |c| ≤ cutoff → Obstruction d T q c (W c)) ∧
      0 < Real.sqrt (d.weight q) ∧ gap ψ (W 0) = 0 ∧
      (∀ β : Joint F, ‖β‖ = 1 → ⟪ψ,β⟫ = 0 →
        Continuation T ((-1 : ℂ)^q) (Resonant.block (Real.sqrt (d.weight q)) ψ β) W →
        GapLaw ψ W) := by
  let d := p.modes hT referenceAxis_unit
  obtain ⟨_,_,_,_,_,_,hpos,hle,_,W,hW,hunique,_,_,_,hobs⟩ :=
    p.theorem41_intrinsic hT hq ha haq
  have hweight : 0 < d.weight q := by
    have hprod : 0 < T^2*d.weight q := hpos.trans_le hle
    exact pos_of_mul_pos_right hprod (sq_nonneg T)
  have hr := Real.sqrt_pos.mpr hweight
  have hz := zero_dyson (d.field.particle 0 q) (by simp) (hW 0)
  have hψ := (d.field.probe 0 q).en
  exact ⟨W,hW,hunique,hobs,hr,gap_zero hψ hz,fun _ hβ hp hc =>
    (theorem42 hT hr (by simp) hψ hz (branches_of_block hT hr (by simp) hψ hβ hp hc)).2⟩
#print axioms theorem41_and_42
end Detector.Boson.Smear
