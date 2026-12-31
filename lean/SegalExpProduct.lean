import SegalExpWeyl

/-! Projective Weyl law. The group with the compensating scalar phase
has the same Segal generator on its entire selfadjoint domain. -/
open Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
namespace Detector.Boson.Weyl
open Detector.Boson Detector.Shell Detector.Generator Detector.General.Affine
set_option maxHeartbeats 1800000

variable (k l : Coeff Labels)
theorem segal_sum_core {m : ℕ} {x : F} (hx : P m x = x) :
    segal (k+l) x = segal k x + segal l x := by
  rw [segal_core _ hx,segal_core _ hx,segal_core _ hx]
  apply (segal_sum (m+1) _ x).unique
  apply ((segal_sum (m+1) k x).add (segal_sum (m+1) l x)).congr_fun
  intro i
  simp only [term,lp.coeFn_add,Pi.add_apply,map_add,add_smul]
  abel

def correction (k l : Coeff Labels) (t : ℝ) : ℂ :=
  Complex.exp ((((t^2 * area k l / 2):ℝ):ℂ) * Complex.I)

theorem corr_zero : correction k l 0 = 1 := by simp [correction]

theorem corr_deriv : HasDerivAt (correction k l) 0 0 := by
  have hd := ((((((hasDerivAt_id' (0:ℝ)).pow 2).mul_const
    (area k l)).div_const 2).ofReal_comp).mul_const Complex.I).cexp
  unfold correction
  simpa using hd

theorem corr_add (t s : ℝ) :
    correction k l (t+s) = correction k l s * correction k l t *
      Detector.Return.phase t (s * area l k) := by
  have ha : area l k = -area k l := by
    rw [area,area,show ⟪l,k⟫ = conj ⟪k,l⟫ from (inner_conj_symm _ _).symm,
      Complex.conj_im,mul_neg]
  rw [ha,correction,correction,correction,Detector.Return.phase,← Complex.exp_add,← Complex.exp_add]
  congr 1
  push_cast
  ring

def product (t : ℝ) : F ≃ₗᵢ[ℂ] F where
  toFun x := correction k l t • displacement k t (displacement l t x)
  invFun x := (displacement l t).symm ((displacement k t).symm ((correction k l t)⁻¹ • x))
  left_inv x := by
    simp only [inv_smul_smul₀ (show correction k l t ≠ 0 from Complex.exp_ne_zero _),
      LinearIsometryEquiv.symm_apply_apply]
  right_inv x := by
    simp only [LinearIsometryEquiv.apply_symm_apply,
      smul_inv_smul₀ (show correction k l t ≠ 0 from Complex.exp_ne_zero _)]
  map_add' x y := by rw [map_add,map_add,smul_add]
  map_smul' z x := by rw [map_smul,map_smul,smul_comm]; rfl
  norm_map' x := by
    change ‖correction k l t • displacement k t (displacement l t x)‖ = _
    rw [norm_smul,correction,Complex.norm_exp_ofReal_mul_I,one_mul]
    simp

theorem product_apply (t : ℝ) (x : F) :
    product k l t x = correction k l t • displacement k t (displacement l t x) := rfl

theorem product_zero (x : F) : product k l 0 x = x := by
  rw [product_apply,disp_zero,disp_zero,corr_zero,one_smul]

theorem product_add (t s : ℝ) (x : F) :
    product k l (t+s) x = product k l t (product k l s x) := by
  simp only [product_apply,corr_add,disp_add,map_smul,exchange l k t s,smul_smul]
  congr 1
  ring

theorem unique_core (U : ℝ → F ≃ₗᵢ[ℂ] F)
    (zero : ∀ x, U 0 x = x) (add : ∀ t s x, U (t+s) x = U t (U s x))
    (core : ∀ (m : ℕ) (x : F), P m x = x →
      HasDerivAt (fun t => U t x) (gen k x) 0) :
    U = displacement k := by
  let Y := fun x y : F => HasDerivAt (fun t => U t x) (-Complex.I • y) 0
  have hu : Autonomous Y U := by
    refine ⟨zero,add,strong_of_dense U p_dense ?_,fun _ _ => Iff.rfl⟩
    rintro v ⟨m,hv⟩
    apply continuous_iff_continuousAt.mpr
    intro t
    have hc : Tendsto (fun r => r - t) (𝓝 t) (𝓝 0) := by
      simpa only [id_eq,sub_self] using (continuous_id.sub continuous_const :
        Continuous (fun r : ℝ => r - t)).tendsto t
    have h := ((U t).continuous.tendsto _).comp ((core m v hv).continuousAt.tendsto.comp hc)
    simpa only [ContinuousAt,Function.comp_def,← add,add_sub_cancel,zero] using h
  have subgraph {x y : F} (h : Y x y) : weakGraph k x y :=
    fun m v hv => symmetric_graph hu h (core m v hv)
  have eq : Y = weakGraph k := by
    funext x y
    exact propext ⟨subgraph, fun h => (selfadjoint hu x y).mpr
      (fun _ _ hv => (weak_selfadjoint k x y).mp h _ _ (subgraph hv))⟩
  rw [eq] at hu
  exact unique_group hu (weak_autonomous k)

theorem product_core (m : ℕ) (x : F) (hx : P m x = x) :
    HasDerivAt (fun t => product k l t x) (gen (k+l) x) 0 := by
  let U := fun t => displacement k (-t)
  have hu : ∀ v, Continuous (fun t => U t v) :=
    fun v => (disp_strong k v).comp continuous_neg
  have hd : HasDerivAt (fun t => displacement l t x - U t ((U 0).symm (displacement l 0 x)))
      (gen (k+l) x) 0 := by
    have dc := (core_deriv k hx (-0)).scomp (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg
    have sym : ∀ r, (U r).symm = displacement k r := fun r => by
      simp only [U,inverse,LinearIsometryEquiv.symm_symm]
    rw [sym,disp_zero,disp_zero]
    simpa only [U,neg_zero,disp_zero,neg_smul,one_smul,sub_neg_eq_add,gen,
      segal_sum_core k l hx,smul_add,add_comm] using (core_deriv l hx 0).sub dc
  have hm := moving_frame (U := U) hu (f := fun t => displacement l t x) hd
  simpa only [product_apply,U,inverse,LinearIsometryEquiv.symm_symm,disp_zero,corr_zero,
    zero_smul,one_smul,add_zero,zero_add] using (corr_deriv k l).smul hm

theorem product_eq : product k l = displacement (k+l) :=
  unique_core (k+l) _ (product_zero k l) (product_add k l) (product_core k l)

theorem common_product (t : ℝ) (x : F) :
    displacement k t (displacement l t x) =
      Detector.Return.phase (t^2) ⟪k,l⟫.im • displacement (k+l) t x := by
  have h : Detector.Return.phase (t^2) ⟪k,l⟫.im * correction k l t = 1 := by
    rw [Detector.Return.phase,correction,area,← Complex.exp_add]
    convert Complex.exp_zero using 2
    push_cast
    ring
  rw [← product_eq,product_apply,smul_smul,h,one_smul]

theorem segal_scale_core {m : ℕ} {x : F} (hx : P m x = x) (a : ℝ) :
    segal ((a:ℂ) • k) x = (a:ℂ) • segal k x := by
  rw [segal_core _ hx,segal_core _ hx]
  apply (segal_sum (m+1) _ x).unique
  apply ((segal_sum (m+1) k x).const_smul (a:ℂ)).congr_fun
  intro i
  simp only [term,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,map_mul,
    Complex.conj_ofReal,mul_smul,smul_add]

theorem rescale (a t : ℝ) :
    displacement ((a:ℂ) • k) t = displacement k (a*t) := by
  have H : (fun r => displacement k (a*r)) = displacement ((a:ℂ) • k) := by
    apply unique_core
    · intro x
      rw [mul_zero,disp_zero]
    · intro r s x
      rw [mul_add,disp_add]
    · intro m x hx
      have h := (core_deriv k hx (a*0)).scomp (0:ℝ)
        ((hasDerivAt_id' (0:ℝ)).const_mul a)
      simp only [mul_zero,mul_one,disp_zero] at h
      rw [gen,segal_scale_core k hx,smul_comm,Complex.coe_smul]
      exact h
  exact (congrFun H t).symm

#print axioms segal_sum_core
#print axioms corr_zero
#print axioms corr_deriv
#print axioms corr_add
#print axioms product_apply
#print axioms product_zero
#print axioms product_add
#print axioms unique_core
#print axioms product_core
#print axioms product_eq
#print axioms common_product
#print axioms segal_scale_core
#print axioms rescale
end Detector.Boson.Weyl
