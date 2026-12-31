import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import AnalyticDichotomy
open MeasureTheory Filter Topology
open scoped ComplexInnerProductSpace Pointwise
noncomputable section
set_option maxHeartbeats 1600000
namespace Detector.General.AnalyticEndpoint

theorem countable_hits {E : Set ℝ} (h : ∀ t, ∀ᶠ s in 𝓝[≠] t, s ∉ E) :
    E.Countable := by
  have l (x : ℝ) : ∃ p q : ℚ, x ∈ Set.Ioo (p:ℝ) (q:ℝ) ∧
      ∀ y ∈ Set.Ioo (p:ℝ) (q:ℝ), y ∈ E → y = x := by
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (h x))
    obtain ⟨p,hp,hpx⟩ := exists_rat_btwn (show x-ε < x by linarith)
    obtain ⟨q,hqx,hq⟩ := exists_rat_btwn (show x < x+ε by linarith)
    refine ⟨p,q,⟨hpx,hqx⟩,fun y hy hyE => ?_⟩
    by_contra hne
    have hh : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith [hy.1,hy.2]
    exact he hh hne hyE
  choose p q hpq using l
  let f := fun x => (p x,q x)
  have hf : Set.InjOn f E := by
    intro x hx y _ hxy
    obtain ⟨hl,hr⟩ := Prod.mk.inj hxy
    apply (hpq y).2 x _ hx
    rw [← hl,← hr]
    exact (hpq x).1
  have hi : Function.Injective (fun x : E => f x) := fun x y hxy =>
    Subtype.ext (hf x.property y.property hxy)
  exact hi.countable

variable {P H : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [MeasurableSpace P] [BorelSpace P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem null_by_lines (μ : Measure P) [μ.IsAddHaarMeasure] [SFinite μ]
    {E : Set P} (he : IsClosed E) (w : P)
    (h : ∀ p : P, ∀ s : ℝ, ∀ᶠ t in 𝓝[≠] s, p+t • (w-p) ∉ E) : μ E = 0 := by
  let f := fun (p : P) (t : ℝ) => p+t • (w-p)
  have hm : MeasurableSet {z : P × ℝ | f z.1 z.2 ∉ E} :=
    (he.isOpen_compl.preimage (show Continuous (fun z : P × ℝ => f z.1 z.2) by
      unfold f; fun_prop)).measurableSet
  have hv : ∀ᵐ p ∂μ, ∀ᵐ t : ℝ, f p t ∉ E := by
    refine Eventually.of_forall fun p => ?_
    rw [ae_iff]
    simp only [not_not]
    exact (countable_hits (E := {t | f p t ∈ E}) (h p)).measure_zero _
  have h1 : ∀ᵐ t : ℝ, t ≠ 1 := by
    rw [ae_iff]
    simp
  obtain ⟨t,ht,ha⟩ := (h1.and ((Measure.ae_ae_comm (p := fun p t => f p t ∉ E) hm).mp hv)).exists
  rw [ae_iff] at ha
  have hne : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  have heq : {p | ¬f p t ∉ E} =
      (fun p : P => (1-t) • p) ⁻¹' ((fun y => t • w + y) ⁻¹' E) := by
    ext p
    simp only [Set.mem_setOf_eq,not_not,Set.mem_preimage,f,smul_sub,sub_smul,one_smul]
    rw [show p + (t • w - t • p) = t • w + (p - t • p) by abel]
  rw [heq,Measure.addHaar_preimage_smul μ hne,measure_preimage_add] at ha
  have hpos : 0 < ENNReal.ofReal |((1-t)^Module.finrank ℝ P)⁻¹| :=
    ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero (pow_ne_zero _ hne)))
  exact (mul_eq_zero.mp ha).resolve_left hpos.ne'

/-- Even the exceptions for one fixed ray have zero Haar measure. -/
theorem null_returns (μ : Measure P) [μ.IsAddHaarMeasure] [SFinite μ]
    (U : P → H ≃ₗᵢ[ℂ] H)
    (hc : ∀ x, Continuous (fun p => U p x))
    (ha : ∀ a b p v, AnalyticOnNhd ℝ (fun t : ℝ => ⟪b,U (p + t • v) a⟫) Set.univ)
    {w : P} (hw : ¬AllReturns U w) :
    μ {p | AllReturns U p} = 0 ∧ ∃ a : H, ‖a‖ = 1 ∧ μ {p | RayReturns U a p} = 0 := by
  obtain ⟨_,_,a,_,hx,_,_,_,_,_,hh⟩ := instability U hc ha hw
  have he := null_by_lines μ (closed_ray U hc hx) w hh
  have hsub : {p | AllReturns U p} ⊆ {p | RayReturns U a p} := by
    rintro p ⟨z,hz⟩
    exact ⟨z,hz a⟩
  exact ⟨measure_mono_null hsub he,a,hx,he⟩

#print axioms countable_hits
#print axioms null_by_lines
#print axioms null_returns
end Detector.General.AnalyticEndpoint
