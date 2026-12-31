import AffineEvolutionDomain

/-! The range of I + irK has zero orthogonal complement, including
at r = 0. This uses only the adjoint graph and uniqueness over zero. -/
open Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000
namespace Detector.Stone
open Detector.Generator
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {K : H → H → Prop} {x y v w : H}

theorem res_add (hk : AdjGraph K) (h : K x y) (h' : K v w) : K (x+v) (y+w) := by
  apply (hk _ _).mpr
  intro a b hab
  rw [inner_add_left,inner_add_left,(hk _ _).mp h a b hab,(hk _ _).mp h' a b hab]

theorem res_sub (hk : AdjGraph K) (h : K x y) (h' : K v w) : K (x-v) (y-w) := by
  apply (hk _ _).mpr
  intro a b hab
  rw [inner_sub_left,inner_sub_left,(hk _ _).mp h a b hab,(hk _ _).mp h' a b hab]

theorem res_scale (hk : AdjGraph K) (h : K x y) (c : ℂ) : K (c • x) (c • y) := by
  apply (hk _ _).mpr
  intro a b hab
  rw [inner_smul_left,inner_smul_left,(hk _ _).mp h a b hab]

theorem res_contract (hk : AdjGraph K) (h : K x y) (r : ℝ) :
    ‖x‖ ≤ ‖x + ((r:ℂ)*Complex.I) • y‖ := by
  have he : conj ⟪x,y⟫ = ⟪x,y⟫ := by
    rw [inner_conj_symm]
    exact ((hk x y).mp h x y h).symm
  have hi : (⟪x,y⟫).im = 0 := by
    have hh := congrArg Complex.im he
    rw [Complex.conj_im] at hh
    linarith
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_add_sq (𝕜 := ℂ),RCLike.re_to_complex,inner_smul_right,
    mul_assoc,Complex.re_ofReal_mul,Complex.I_mul_re,hi,neg_zero,mul_zero,mul_zero,add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

variable [CompleteSpace H]

theorem shift_dense (hk : AdjGraph K) (hu : ∀ y, K 0 y → y = 0) (r : ℝ) :
    Dense {a | ∃ x y, K x y ∧ x + ((r:ℂ)*Complex.I) • y = a} := by
  let c : ℂ := (r:ℂ)*Complex.I
  let M : Submodule ℂ H :=
    { carrier := {a | ∃ x y, K x y ∧ x + c • y = a}
      zero_mem' := by
        refine ⟨0,0,(hk _ _).mpr ?_,by simp⟩
        intro a b _
        simp
      add_mem' := by
        rintro _ _ ⟨x,y,h,rfl⟩ ⟨v,w,h',rfl⟩
        refine ⟨_,_,res_add hk h h',?_⟩
        rw [smul_add]
        abel
      smul_mem' := by
        rintro z _ ⟨x,y,h,rfl⟩
        refine ⟨_,_,res_scale hk h z,?_⟩
        rw [smul_add,smul_comm c z] }
  change Dense (M : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  apply M.orthogonal.eq_bot_iff.mpr
  intro a ha
  have hw : K (conj c • a) (-a) := by
    apply (hk _ _).mpr
    intro v w hv
    have ho := (Submodule.mem_orthogonal' M a).mp ha _ ⟨v,w,hv,rfl⟩
    rw [inner_add_right,inner_smul_right] at ho
    rw [inner_smul_left,starRingEnd_self_apply,inner_neg_left]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact ho)
  have he : conj c • a + (((-r:ℝ):ℂ)*Complex.I) • (-a) = 0 := by
    simp only [c,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,
      neg_mul,mul_neg,smul_neg,add_neg_cancel]
  have hh := res_contract hk hw (-r)
  rw [he,norm_zero] at hh
  have hz := norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
  rw [hz] at hw
  exact neg_eq_zero.mp (hu _ hw)

theorem graph_dense (hk : AdjGraph K) (hu : ∀ y, K 0 y → y = 0) :
    Dense {x | ∃ y, K x y} := by
  simpa using shift_dense hk hu 0

#print axioms shift_dense
#print axioms graph_dense
end Detector.Stone
