import LatEvolutionDerivative

/-! Equality with the prescribed autonomous physical evolution for every time.
The comparison uses graph orbits and a constant cross inner product. -/
open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
namespace Detector.Spectral
open Detector.Generator Detector.Stone
variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : Model X H} {r : X → ℂ} {e : X → ℝ} {K : H → H → Prop}
  {G : ℝ → H ≃ₗᵢ[ℂ] H} {A : ℝ → H →L[ℂ] H}

open Detector.General.Affine

theorem dynamics_rep (hG : Autonomous K G) (P : Reg K 1) (hR : Rep M r P.R)
    (hw : ∀ t : ℝ, ∃ A, Rep M (fun z => wave t (e z)) A)
    (he : ∀ x, ∀ᵐ z ∂M.μ x, (1+Complex.I*(e z:ℂ))*r z=1) (t : ℝ) :
    Rep M (fun z => wave t (e z)) (G t : H →L[ℂ] H) := by
  choose A ha using hw
  have hk := selfadjoint hG
  have h0 : A 0 = 1 := by
    apply (ha 0).unique
    simpa [wave] using Rep.one M
  have hnorm (x : H) : ‖A t x‖^2 = ‖x‖^2 := by
    rw [(ha t).integral_sq]
    simpa only [wave_unit,ContinuousLinearMap.one_apply,norm_one] using
      ((Rep.one M).integral_sq x).symm
  have core (x y : H) (hx : K x y) : A t x = G t x := by
    let f := fun s => ⟪A s x,G s x⟫
    have hf (s : ℝ) : HasDerivAt f 0 s := by
      obtain ⟨hA,dA⟩ := wave_graph_deriv hk P hR ha he hx s
      obtain ⟨hB,dB⟩ := hG.domain hx s
      have hm := (hk _ _).mp hA _ _ hB
      simpa only [hm,sub_self,mul_zero] using pairing_zero dA dB
    have hv := is_const_of_deriv_eq_zero
      (fun s => (hf s).differentiableAt) (fun s => (hf s).deriv) t 0
    dsimp only [f] at hv
    rw [h0,ContinuousLinearMap.one_apply,hG.zero] at hv
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [norm_sub_sq (𝕜 := ℂ),hv,← norm_sq_eq_re_inner,hnorm,LinearIsometryEquiv.norm_map]
    ring
  have hEq : A t = (G t : H →L[ℂ] H) := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨a,hx,ht⟩ := mem_closure_iff_seq_limit.mp (dense_domain hG x)
    apply tendsto_nhds_unique (((A t).continuous.tendsto _).comp ht)
    apply (((G t).continuous.tendsto _).comp ht).congr
    intro n
    obtain ⟨y,hy⟩ := hx n
    exact (core _ _ hy).symm
  rw [← hEq]
  exact ha t

#print axioms dynamics_rep
end Detector.Spectral
