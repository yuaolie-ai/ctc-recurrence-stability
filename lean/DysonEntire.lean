import GeneralInstability
import AnalyticDichotomy

/-! A power series with values in bounded operators. Coefficients come from
strong integrals, only the sum in the coupling uses the operator norm. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
namespace Detector.General.Affine
open Detector.Instability
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : ℝ → H →L[ℂ] H} {M : ℝ}

def coefficient (hc : ∀ x, Continuous (fun t => A t x)) (hb : ∀ t, ‖A t‖ ≤ M)
    (T : ℝ) (n : ℕ) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x => dysonCoeff A 0 n x T
      map_add' := fun x y => coeff_add hc hb 0 n x y T
      map_smul' := fun z x => dysonCoeff_smul 0 n z x T }
    ((M * |T-0|)^n / (n.factorial : ℝ)) (fun x => dysonCoeff_norm hb 0 n x T)

theorem coefficient_norm (hc : ∀ x, Continuous (fun t => A t x)) (hb : ∀ t, ‖A t‖ ≤ M)
    (T : ℝ) (n : ℕ) :
    ‖coefficient hc hb T n‖ ≤ (M * |T|)^n / (n.factorial : ℝ) := by
  have hM := (norm_nonneg _).trans (hb 0)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  simpa only [sub_zero] using dysonCoeff_norm hb 0 n x T

variable (hc : ∀ x, Continuous (fun t => A t x)) (hb : ∀ t, ‖A t‖ ≤ M)

theorem entire_sum (T : ℝ) (z : ℂ) :
    Summable (fun n : ℕ => z^n • coefficient hc hb T n) := by
  refine Summable.of_norm_bounded _ (Real.summable_pow_div_factorial (‖z‖ * (M * |T|))) ?_
  intro n
  rw [norm_smul,norm_pow,mul_pow,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (coefficient_norm hc hb T n) (by positivity)

def series (T : ℝ) (z : ℂ) := ∑' n : ℕ, z^n • coefficient hc hb T n

theorem entire (T : ℝ) : AnalyticOnNhd ℂ (series hc hb T) Set.univ := by
  let p : FormalMultilinearSeries ℂ ℂ (H →L[ℂ] H) :=
    fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (coefficient hc hb T n)
  have hr : p.radius = ⊤ := by
    apply ENNReal.eq_top_of_forall_nnreal_le
    intro r
    obtain ⟨C, hC⟩ :=
      (entire_sum hc hb T ((r:ℝ):ℂ)).tendsto_atTop_zero.norm.bddAbove_range
    apply p.le_radius_of_bound C
    intro n
    have h := hC (Set.mem_range_self n)
    change ‖((r:ℝ):ℂ)^n • coefficient hc hb T n‖ ≤ C at h
    rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg r.coe_nonneg,
      mul_comm] at h
    simpa only [p,ContinuousMultilinearMap.norm_mkPiRing] using h
  have hp : HasFPowerSeriesOnBall (series hc hb T) p 0 ⊤ := by
    refine ⟨hr.ge,by simp,?_⟩
    intro z _
    rw [zero_add]
    refine (entire_sum hc hb T z).hasSum.congr_fun ?_
    intro n
    simp [p,ContinuousMultilinearMap.mkPiRing_apply]
  exact fun z _ => hp.analyticAt_of_mem (edist_lt_top z 0)

theorem series_apply (T : ℝ) (z : ℂ) (x : H) :
    HasSum (fun n : ℕ => z^n • dysonCoeff A 0 n x T) (series hc hb T z x) :=
  (ContinuousLinearMap.apply ℂ H x).hasSum (entire_sum hc hb T z).hasSum

#print axioms coefficient_norm
#print axioms entire_sum
#print axioms entire
#print axioms series_apply
end Detector.General.Affine
