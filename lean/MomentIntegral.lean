import MeasureLimits
import LatResolvent

/-! The squared norm of each spectral truncation is a nonnegative
integral. Monotone convergence in the extended nonnegative reals gives
finiteness of the second moment from convergence of the truncations. -/
open Filter Topology MeasureTheory
noncomputable section
namespace Detector.Spectral
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : Model X H} {e : X → ℝ} {L : ℕ → H →L[ℂ] H} {K : H → H → Prop}
  (hL : ∀ n : ℕ, Rep M (fun z => if |e z| ≤ (n:ℝ) then (e z:ℂ) else 0) (L n))
  (hlim : ∀ x y, K x y ↔ Tendsto (fun n => L n x) atTop (𝓝 y))

def momentCut (e : X → ℝ) (n : ℕ) (z : X) : ℂ :=
  if |e z| ≤ (n:ℝ) then (e z:ℂ) else 0

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem momentCut_limit (e : X → ℝ) (z : X) :
    Tendsto (fun n => momentCut e n z) atTop (𝓝 (e z:ℂ)) := by
  obtain ⟨N,hN⟩ := exists_nat_ge |e z|
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (if_pos (hN.trans (Nat.cast_le.mpr hn))).symm

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem momentCut_sq (e : X → ℝ) (n : ℕ) (z : X) :
    ‖momentCut e n z‖^2 = if |e z| ≤ (n:ℝ) then e z ^ 2 else 0 := by
  unfold momentCut
  split <;> simp [Complex.norm_real,Real.norm_eq_abs]

include hL hlim in
theorem extended_moment {x y : H} (hxy : K x y) :
    ENNReal.ofReal (‖y‖^2) = ∫⁻ z, ENNReal.ofReal (e z ^ 2) ∂M.μ x := by
  let g := fun n z => ‖momentCut e n z‖^2
  have hi (n : ℕ) : Integrable (g n) (M.μ x) := by
    refine (integrable_const ((n:ℝ)^2)).mono'
      ((hL n).meas.norm.pow_const 2).aestronglyMeasurable ?_
    refine Eventually.of_forall fun z => ?_
    dsimp only [g]
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),momentCut_sq]
    split
    · rename_i h
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
    exact sq_nonneg _
  have ht := lintegral_tendsto_of_tendsto_of_monotone
    (μ := M.μ x) (f := fun n z => ENNReal.ofReal (g n z))
    (F := fun z => ENNReal.ofReal (e z ^ 2))
    (fun n => (hi n).aemeasurable.ennreal_ofReal)
    (Eventually.of_forall fun z m n hmn => by
      apply ENNReal.ofReal_le_ofReal
      simp only [g,momentCut_sq]
      split
      · rename_i hm
        rw [if_pos (hm.trans (Nat.cast_le.mpr hmn))]
      split <;> first | exact sq_nonneg _ | exact le_rfl)
    (Eventually.of_forall fun z => by
      have hl := (ENNReal.continuous_ofReal.tendsto _).comp ((momentCut_limit e z).norm.pow 2)
      simpa only [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hl)
  have hy := (ENNReal.continuous_ofReal.tendsto _).comp (((hlim x y).mp hxy).norm.pow 2)
  refine tendsto_nhds_unique (hy.congr fun n => ?_) ht
  dsimp only [Function.comp_apply]
  rw [(hL n).integral_sq]
  exact ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall fun _ => sq_nonneg _)

include hL hlim in
theorem moment_integrable (hme : Measurable e) {x y : H} (hxy : K x y) :
    Integrable (fun z => e z ^ 2) (M.μ x) := by
  refine ⟨(hme.pow_const 2).aestronglyMeasurable,?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mpr
  rw [← extended_moment hL hlim hxy]
  exact ENNReal.ofReal_lt_top

include hL hlim in
theorem norm_moment (hme : Measurable e) {x y : H} (hxy : K x y) :
    ‖y‖^2 = ∫ z, e z^2 ∂M.μ x := by
  have nn : 0 ≤ᵐ[M.μ x] fun z => e z ^ 2 := Eventually.of_forall fun _ => sq_nonneg _
  have h := extended_moment hL hlim hxy
  rw [← ofReal_integral_eq_lintegral_ofReal (moment_integrable hL hlim hme hxy) nn] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (integral_nonneg_of_ae nn)).mp h

#print axioms momentCut_limit
#print axioms momentCut_sq
#print axioms extended_moment
#print axioms moment_integrable
#print axioms norm_moment
end Detector.Spectral
