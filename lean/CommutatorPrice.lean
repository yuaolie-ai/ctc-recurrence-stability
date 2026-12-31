import CommutatorPriceFinite

/-! The first nonscalar term, at any positive order in operator norm.
The cost uses +∞ when no invariant density exists. -/
open scoped ENNReal ComplexInnerProductSpace
open Filter Topology Asymptotics Detector.Return
noncomputable section
namespace Detector.Tolerance
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {x : H} {U : ℝ → H ≃ₗᵢ[ℂ] H} {C : H →L[ℂ] H} {z : ℝ → ℂ} {m : ℕ}
set_option maxHeartbeats 1300000

def centered (U : ℝ → H ≃ₗᵢ[ℂ] H) (z : ℝ → ℂ) (u : ℝ) : H →L[ℂ] H :=
  (U u).toContinuousLinearEquiv.toContinuousLinearMap - z u • ContinuousLinearMap.id ℂ H

def leading (U : ℝ → H ≃ₗᵢ[ℂ] H) (z : ℝ → ℂ) (m : ℕ) (u : ℝ) :=
  (u^m)⁻¹ • centered U z u

/-- No regularity of the scalar part is needed. -/
def Expansion (U : ℝ → H ≃ₗᵢ[ℂ] H) (z : ℝ → ℂ) (m : ℕ) (C : H →L[ℂ] H) :=
  (fun u => centered U z u - u^m • C) =o[𝓝[≠] (0:ℝ)] (fun u => |u|^m)

theorem leading_limit (h : Expansion U z m C) :
    Tendsto (leading U z m) (𝓝[≠] (0:ℝ)) (𝓝 C) := by
  have ho : (fun u => centered U z u - u^m • C) =o[𝓝[≠] (0:ℝ)] (fun u => u^m) := by
    apply isLittleO_iff.mpr
    intro ε hε
    filter_upwards [Asymptotics.IsLittleO.def h hε] with u hu
    simpa [Real.norm_eq_abs,abs_pow] using hu
  have ht := ho.tendsto_inv_smul_nhds_zero
  rw [← zero_add C]
  apply (ht.add (tendsto_const_nhds (x := C))).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hn : u ≠ 0 := hu
  simp only [leading,smul_sub,inv_smul_smul₀ (pow_ne_zero m hn),sub_add_cancel]

theorem leading_commutes (U : ℝ → H ≃ₗᵢ[ℂ] H) (z : ℝ → ℂ) (m : ℕ) (u : ℝ)
    (σ : H →L[ℂ] H) (hs : ∀ v, U u (σ v) = σ (U u v)) (v : H) :
    leading U z m u (σ v) = σ (leading U z m u v) := by
  change (u^m)⁻¹ • (U u (σ v) - z u • σ v) = σ ((u^m)⁻¹ • (U u v - z u • v))
  rw [hs,← Complex.coe_smul,← Complex.coe_smul,map_smul,map_sub,map_smul]

variable [CompleteSpace H]

/-- For a specified pure target the stronger factor 2
follows from the pure-reference estimate on the operator norm. -/
theorem higher_order_gap (hx : ‖x‖ = 1)
    (hC : bracket C (rankOne x) ≠ 0) (h : Expansion U z m C) :
    0 < ‖bracket C (rankOne x)‖ / (2*‖C‖) ∧
    ENNReal.ofReal (‖bracket C (rankOne x)‖ / (2*‖C‖)) ≤
      liminf (fun u => extendedCost x (U u) 0) (𝓝[≠] (0:ℝ)) := by
  have hc : C ≠ 0 := by
    rintro rfl
    apply hC
    ext v
    simp [bracket]
  have hp := norm_pos_iff.mpr hc
  refine ⟨div_pos (norm_pos_iff.mpr hC) (by positivity),?_⟩
  have ht := leading_limit h
  have ht' : Tendsto (fun u => bracket (leading U z m u) (rankOne x))
      (𝓝[≠] (0:ℝ)) (𝓝 (bracket C (rankOne x))) := by
    have hP := tendsto_const_nhds (f := 𝓝[≠] (0:ℝ)) (x := rankOne x)
    exact (ht.mul hP).sub (hP.mul ht)
  have hd := ht'.norm.div (ht.norm.const_mul 2) (by positivity)
  have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hd
  apply le_of_forall_lt_imp_le_of_dense
  intro r hr
  refine le_liminf_of_le (h := ?_)
  filter_upwards [he.eventually (lt_mem_nhds hr),ht.eventually_ne hc] with u hu hn
  exact le_trans (le_of_lt hu) (finite_cost hx hn (leading_commutes U z m u))

/-- In particular the manuscript's constant is valid, with a fixed
preparation chosen solely from the nonscalar coefficient. -/
theorem first_nonscalar (hm : 1 ≤ m) (h : Expansion U z m C)
    (hc : ¬ ∃ c : ℂ, ∀ v, C v = c • v) :
    ∃ x : H, ‖x‖ = 1 ∧ bracket C (rankOne x) ≠ 0 ∧
      0 < ‖bracket C (rankOne x)‖ / (4*‖C‖) ∧
      ENNReal.ofReal (‖bracket C (rankOne x)‖ / (4*‖C‖)) ≤
        liminf (fun u => extendedCost x (U u) 0) (𝓝[≠] (0:ℝ)) ∧
      Tendsto (centered U z) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
  obtain ⟨x,hx,hb⟩ := bracket_nonzero hc
  obtain ⟨hp,hl⟩ := higher_order_gap hx hb h
  have hh : ‖bracket C (rankOne x)‖ / (4*‖C‖) =
      (‖bracket C (rankOne x)‖ / (2*‖C‖))/2 := by ring
  refine ⟨x,hx,hb,by rw [hh]; positivity,
    le_trans (ENNReal.ofReal_le_ofReal (by rw [hh]; linarith)) hl,?_⟩
  have hz : Tendsto (fun u => u^m) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    simpa [zero_pow (by omega : m ≠ 0)] using
      ((show Tendsto (fun u : ℝ => u) (𝓝[≠] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).pow m)
  have ht := hz.smul (leading_limit h)
  rw [zero_smul] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hn : u ≠ 0 := hu
  exact smul_inv_smul₀ (pow_ne_zero m hn) _

#print axioms leading_limit
#print axioms leading_commutes
#print axioms higher_order_gap
#print axioms first_nonscalar
end Detector.Tolerance
