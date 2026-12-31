import SegalExpProduct

/-! Unrestricted projective displacement law and the conventional
complex label D(f) = exp(a†(f) - a(f)). Real scaling of this label
parametrizes the one-parameter group associated to the field Φ(i f).
The annihilation operator is conjugate-linear in its label. -/
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
namespace Detector.Boson.Weyl
open Detector.Boson Detector.Shell
open ContinuousLinearMap (adjoint)
set_option maxHeartbeats 1500000
variable (k l : Coeff Labels)

theorem weak_add {x y z : F} (hk : weakGraph k x y) (hl : weakGraph l x z) :
    weakGraph (k+l) x (y+z) := by
  intro m v hv
  rw [segal_sum_core k l hv,inner_add_right,inner_add_left,hk _ _ hv,hl _ _ hv]

theorem weak_scale {x y : F} (hk : weakGraph k x y) (a : ℝ) :
    weakGraph ((a:ℂ) • k) x ((a:ℂ) • y) := by
  intro m v hv
  rw [segal_scale_core k hv,inner_smul_right,inner_smul_left,Complex.conj_ofReal,hk _ _ hv]

theorem projective (s t : ℝ) (x : F) :
    displacement k s (displacement l t x) =
      Detector.Return.phase (s*t) ⟪k,l⟫.im •
        displacement ((s:ℂ) • k + (t:ℂ) • l) 1 x := by
  have hp : Detector.Return.phase ((1:ℝ)^2) ⟪(s:ℂ) • k,(t:ℂ) • l⟫.im =
      Detector.Return.phase (s*t) ⟪k,l⟫.im := by
    simp only [inner_smul_left,inner_smul_right,Complex.conj_ofReal,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    unfold Detector.Return.phase
    congr 3
    ring
  simpa only [rescale,mul_one,hp] using
    common_product ((s:ℂ) • k) ((t:ℂ) • l) 1 x

def D (f : Coeff Labels) : F ≃ₗᵢ[ℂ] F := displacement (Complex.I • f) 1

theorem D_real (a : ℝ) : D ((a:ℂ) • k) = displacement (Complex.I • k) a := by
  rw [D,smul_comm,rescale,mul_one]

theorem D_projective (x : F) :
    D k (D l x) = Complex.exp (-((⟪k,l⟫.im:ℝ):ℂ) * Complex.I) • D (k+l) x := by
  have h : ⟪Complex.I • k, Complex.I • l⟫ = ⟪k,l⟫ := by
    rw [inner_smul_left,inner_smul_right,Complex.conj_I,← mul_assoc,neg_mul,
      Complex.I_mul_I,neg_neg,one_mul]
  unfold D
  rw [common_product,h,smul_add]
  simp [Detector.Return.phase]

theorem D_zero (x : F) : D 0 x = x := by
  simpa only [Complex.ofReal_zero,zero_smul,disp_zero] using
    congrArg (fun U : F ≃ₗᵢ[ℂ] F => U x) (D_real (0 : Coeff Labels) 0)

theorem D_neg : D (-k) = (D k).symm := by
  simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_smul,one_smul,inverse,D] using
    D_real k (-1)

theorem ann_antilinear (m : ℕ) (z : ℂ) :
    annihilator m (z • k) = conj z • annihilator m k := by
  apply (ann_sum m (z • k)).unique
  apply ((ann_sum m k).const_smul (conj z)).congr_fun
  intro i
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,map_mul,mul_smul]

theorem creation_minus_annihilation {m : ℕ} {x : F} (hx : P m x = x) (z : ℂ) :
    gen (Complex.I • (z • k)) x =
      z • adjoint (annihilator (m+1) k) x - conj z • annihilator (m+1) k x := by
  rw [gen,segal_core _ hx,segalCut,ann_antilinear,ann_antilinear]
  rw [map_smulₛₗ,map_smulₛₗ,Complex.conj_conj,Complex.conj_conj,Complex.conj_I]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_add]
  rw [smul_smul,smul_smul (-Complex.I) Complex.I,neg_mul, mul_neg,neg_neg,
    Complex.I_mul_I,neg_mul,Complex.I_mul_I,neg_neg,neg_smul,one_smul,one_smul]
  abel

theorem D_deriv {m : ℕ} {x : F} (hx : P m x = x) (z : ℂ) :
    HasDerivAt (fun t : ℝ => D ((t:ℂ) • (z • k)) x)
      (z • adjoint (annihilator (m+1) k) x - conj z • annihilator (m+1) k x) 0 := by
  simp_rw [D_real]
  simpa only [disp_zero,creation_minus_annihilation k hx] using
    core_deriv (Complex.I • (z • k)) hx 0

open Filter Topology

/-- Label continuity starts on a fixed particle cutoff and then extends
by isometry. The bound depends on m and gives no estimate in operator norm. -/
theorem D_core_norm {m : ℕ} {x : F} (hx : P m x = x) :
    ‖D k x - x‖ ≤ 2*‖k‖*Real.sqrt ((m:ℝ)+1)*‖x‖ := by
  let j := Complex.I • k
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => displacement j t x)
    (f' := fun t => displacement j t (gen j x)) (C := ‖gen j x‖)
    (fun t _ => (core_deriv j hx t).hasDerivWithinAt)
    (fun t _ => le_of_eq ((displacement j t).norm_map _))
    (Set.mem_univ (0:ℝ)) (Set.mem_univ 1)
  simp only [disp_zero,sub_zero,norm_one,mul_one] at h
  apply h.trans
  simpa only [j,norm_smul,Complex.norm_I,one_mul] using gen_bound j hx

theorem D_core_limit {m : ℕ} {x : F} (hx : P m x = x) :
    Tendsto (fun h => D h x) (𝓝 0) (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous (fun k : Coeff Labels => 2*‖k‖*Real.sqrt ((m:ℝ)+1)*‖x‖) := by
    fun_prop
  have he := hc.tendsto 0
  simp only [norm_zero,mul_zero,zero_mul] at he
  exact squeeze_zero (fun k => norm_nonneg _) (fun k => D_core_norm k hx) he

theorem D_core_strong {m : ℕ} {x : F} (hx : P m x = x) :
    Continuous (fun k => D k x) := by
  apply continuous_iff_continuousAt.mpr
  intro k
  have hs : Tendsto (fun h => h-k) (𝓝 k) (𝓝 0) := by
    simpa only [id_eq,sub_self] using (continuous_id.sub continuous_const :
      Continuous (fun r : Coeff Labels => r-k)).tendsto k
  have hv := (D_core_limit hx).comp hs
  have hp := ((D k).continuous.tendsto _).comp hv
  have hc : Continuous (fun h : Coeff Labels =>
      Complex.exp (((⟪k,h-k⟫.im:ℝ):ℂ)*Complex.I)) := by fun_prop
  have ht := hc.tendsto k
  simp only [sub_self,inner_zero_right,Complex.zero_im,Complex.ofReal_zero,zero_mul,
    Complex.exp_zero] at ht
  have h := ht.smul hp
  rw [one_smul] at h
  refine h.congr (fun r => ?_)
  simp only [Function.comp_apply,D_projective,smul_smul,← Complex.exp_add,
    neg_mul,add_neg_cancel,Complex.exp_zero,one_smul,add_sub_cancel]

theorem D_strong (x : F) : Continuous (fun h => D h x) := by
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (p_dense x)
  have hu : TendstoUniformly (fun n k => D k (v n)) (fun k => D k x) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with n hn
    intro u
    rw [(D u).isometry.dist_eq,dist_comm]
    exact hn
  apply hu.continuous
  refine Eventually.of_forall fun n => ?_
  obtain ⟨m,hm⟩ := hv n
  exact D_core_strong hm

#print axioms weak_add
#print axioms weak_scale
#print axioms projective
#print axioms D_real
#print axioms D_projective
#print axioms D_zero
#print axioms D_neg
#print axioms ann_antilinear
#print axioms creation_minus_annihilation
#print axioms D_deriv
#print axioms D_core_norm
#print axioms D_core_limit
#print axioms D_core_strong
#print axioms D_strong
end Detector.Boson.Weyl
