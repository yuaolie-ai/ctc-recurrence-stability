import StrongDyson

/-! The unnormalized time integral of a bounded perturbation in the
interaction picture. We integrate on each vector, so strong continuity
of the background suffices even for an unbounded free Hamiltonian. -/
open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace Interval
noncomputable section
namespace Detector.General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (G : ℝ → H ≃ₗᵢ[ℂ] H)

/-- Interaction picture for a static perturbation. -/
def rotating (V : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  (G t).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (V.comp (G t).toContinuousLinearEquiv.toContinuousLinearMap)

theorem rotating_apply (V : H →L[ℂ] H) (t : ℝ) (x : H) :
    rotating G V t x = (G t).symm (V (G t x)) := rfl

theorem rotating_bound (V : H →L[ℂ] H) (t : ℝ) : ‖rotating G V t‖ ≤ ‖V‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun x => ?_)
  rw [rotating_apply,LinearIsometryEquiv.norm_map]
  simpa only [LinearIsometryEquiv.norm_map] using V.le_opNorm (G t x)

theorem rotating_strong (hc : ∀ x, Continuous (fun t => G t x)) (V : H →L[ℂ] H) (x : H) :
    Continuous (fun t => rotating G V t x) := by
  refine continuous_iff_continuousAt.mpr (fun s => ?_)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h : Continuous (fun t => V (G t x) - G t (rotating G V s x)) :=
    (V.continuous.comp (hc x)).sub (hc _)
  have hz : V (G s x) - G s (rotating G V s x) = 0 := by
    rw [rotating_apply,LinearIsometryEquiv.apply_symm_apply,sub_self]
  have hn := h.norm.tendsto s
  rw [hz,norm_zero] at hn
  refine hn.congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← (G t).norm_map (rotating G V t x - rotating G V s x),map_sub,
    rotating_apply G V t, LinearIsometryEquiv.apply_symm_apply]

theorem rotating_symm (V : H →L[ℂ] H) (hs : ∀ x y, ⟪x,V y⟫ = ⟪V x,y⟫)
    (t : ℝ) (x y : H) : ⟪x,rotating G V t y⟫ = ⟪rotating G V t x,y⟫ := by
  rw [rotating_apply,rotating_apply, ← (G t).inner_map_eq_flip,
    (G t).symm.inner_map_eq_flip, LinearIsometryEquiv.symm_symm, hs]

variable (T : ℝ) (hc : ∀ x, Continuous (fun t => G t x))

private theorem integral_bound (V : H →L[ℂ] H) (x : H) :
    ‖∫ t in (0:ℝ)..T, rotating G V t x‖ ≤ |T| * ‖V‖ * ‖x‖ := by
  have hb (t : ℝ) : ‖rotating G V t x‖ ≤ ‖V‖ * ‖x‖ :=
    ((rotating G V t).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (rotating_bound G V t) (norm_nonneg x))
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => hb t)).trans_eq ?_
  rw [sub_zero,mul_comm _ |T|,mul_assoc]

private def integralOp (V : H →L[ℂ] H) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x => ∫ t in (0:ℝ)..T, rotating G V t x
      map_add' := by
        intro x y
        simp only [map_add]
        exact intervalIntegral.integral_add
          ((rotating_strong G hc V x).intervalIntegrable 0 T)
          ((rotating_strong G hc V y).intervalIntegrable 0 T)
      map_smul' := by
        intro z x
        simp only [map_smul,RingHom.id_apply,intervalIntegral.integral_smul] }
    (|T| * ‖V‖) (integral_bound G T V)

private theorem integralOp_apply (V : H →L[ℂ] H) (x : H) :
    integralOp G T hc V x = ∫ t in (0:ℝ)..T, rotating G V t x := rfl

/-- Unnormalized operator average, continuous in the operator norm. -/
def average : (H →L[ℂ] H) →L[ℝ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous
    { toFun := integralOp G T hc
      map_add' := by
        intro V W
        apply ContinuousLinearMap.ext
        intro x
        have add (t : ℝ) : rotating G (V + W) t x =
            rotating G V t x + rotating G W t x := by
          simp only [rotating_apply,ContinuousLinearMap.add_apply,map_add]
        simp only [ContinuousLinearMap.add_apply,integralOp_apply,add]
        exact intervalIntegral.integral_add
          ((rotating_strong G hc V x).intervalIntegrable 0 T)
          ((rotating_strong G hc W x).intervalIntegrable 0 T)
      map_smul' := by
        intro c V
        apply ContinuousLinearMap.ext
        intro x
        have scale (t : ℝ) : rotating G (c • V) t x = c • rotating G V t x := by
          simp only [rotating_apply,ContinuousLinearMap.smul_apply,← Complex.coe_smul,map_smul]
        simp only [ContinuousLinearMap.smul_apply,integralOp_apply,scale,RingHom.id_apply,
          intervalIntegral.integral_smul] }
    |T| (fun V => ContinuousLinearMap.opNorm_le_bound _ (by positivity) (integral_bound G T V))

theorem average_apply (V : H →L[ℂ] H) (x : H) :
    average G T hc V x = ∫ t in (0:ℝ)..T, rotating G V t x := rfl

theorem average_bound (V : H →L[ℂ] H) : ‖average G T hc V‖ ≤ |T| * ‖V‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (integral_bound G T V)

theorem average_commuting [CompleteSpace H] (V : H →L[ℂ] H)
    (hv : ∀ t x, V (G t x) = G t (V x)) (x : H) :
    average G T hc V x = (T:ℂ) • V x := by
  simp only [average_apply,rotating_apply,hv,LinearIsometryEquiv.symm_apply_apply,
    intervalIntegral.integral_const,sub_zero,Complex.coe_smul]

#print axioms rotating_apply
#print axioms rotating_bound
#print axioms rotating_strong
#print axioms rotating_symm
#print axioms average
#print axioms average_apply
#print axioms average_bound
#print axioms average_commuting
end Detector.General
