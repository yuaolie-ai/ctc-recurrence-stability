import GraphSpectrumInverse

/-! The spectrum of a self-adjoint operator is real and closed. Its points
are precisely the limits of arbitrarily accurate unit approximate modes.
The definition is via a bounded inverse on the ambient Hilbert space. -/
open Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000
namespace Detector.Spectral
open Detector.Generator Detector.Stone
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {K : H → H → Prop} {z : ℂ} {c : ℝ}

variable [CompleteSpace H]

theorem approx_iff (hk : AdjGraph K) (hu : ∀ y, K 0 y → y = 0) (z : ℂ) :
    z ∈ spec K ↔
      ∀ ε : ℝ, 0 < ε → ∃ x y, K x y ∧ ‖x‖ = 1 ∧ ‖y - z • x‖ < ε := by
  constructor
  · intro hz ε hε
    by_contra h
    push_neg at h
    obtain ⟨B,hB,_⟩ := bounded_inverse hk hε (scale_lower hk hu h)
    exact hz ⟨B,hB⟩
  · rintro h ⟨B,hB⟩
    have hp : 0 < ‖B‖ + 1 := by positivity
    obtain ⟨x,y,hxy,hx,hy⟩ := h (‖B‖ + 1)⁻¹ (inv_pos.mpr hp)
    have hb := B.le_opNorm (y - z • x)
    rw [(hB x y).mp hxy,hx] at hb
    have hc := mul_lt_mul_of_pos_left hy hp
    rw [mul_inv_cancel₀ hp.ne'] at hc
    exact (not_le.mpr hc) (hb.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)))

theorem spec_real (hk : AdjGraph K) (hu : ∀ y, K 0 y → y = 0) {z : ℂ}
    (hz : z ∈ spec K) : z = (z.re:ℂ) := by
  apply Complex.ext
  · rfl
  rw [Complex.ofReal_im]
  by_contra h
  obtain ⟨x,y,hxy,hx,hy⟩ := (approx_iff hk hu z).mp hz |z.im| (abs_pos.mpr h)
  have hs : conj ⟪x,y⟫ = ⟪x,y⟫ := by
    rw [inner_conj_symm]
    exact ((hk x y).mp hxy x y hxy).symm
  have hi : (⟪x,y⟫).im = 0 := by
    have hh := congrArg Complex.im hs
    rw [Complex.conj_im] at hh
    linarith
  have hit := (Complex.abs_im_le_norm ⟪x,y - z • x⟫).trans (norm_inner_le_norm _ _)
  have he : ⟪x,x⟫ = 1 := by rw [inner_self_eq_norm_sq_to_K,hx]; simp
  rw [inner_sub_right,inner_smul_right,he,mul_one,Complex.sub_im,hi,zero_sub,abs_neg,
    hx,one_mul] at hit
  exact (not_le.mpr hy) hit

theorem spec_closed (hk : AdjGraph K) (hu : ∀ y, K 0 y → y = 0) :
    IsClosed (spec K) := by
  have he : closure (spec K) = spec K := by
    apply Set.Subset.antisymm _ subset_closure
    intro z hz
    apply (approx_iff hk hu z).mpr
    intro ε hε
    obtain ⟨w,hw,hd⟩ := Metric.mem_closure_iff.mp hz (ε/2) (half_pos hε)
    obtain ⟨x,y,hxy,hx,hy⟩ := (approx_iff hk hu w).mp hw (ε/2) (half_pos hε)
    refine ⟨x,y,hxy,hx,?_⟩
    have hdiff : ‖(w-z) • x‖ < ε/2 := by
      rw [norm_smul,hx,mul_one,← dist_eq_norm,dist_comm]
      exact hd
    have hh : y - z • x = y - w • x + (w-z) • x := by rw [sub_smul]; abel
    rw [hh]
    exact lt_of_le_of_lt (norm_add_le _ _) ((add_lt_add hy hdiff).trans_eq (add_halves ε))
  rw [← he]
  exact isClosed_closure

theorem real_spec_closed (hk : AdjGraph K) (hu : ∀ y, K 0 y → y = 0) :
    IsClosed {r : ℝ | (r:ℂ) ∈ spec K} :=
  (spec_closed hk hu).preimage Complex.continuous_ofReal

#print axioms approx_iff
#print axioms spec_real
#print axioms spec_closed
#print axioms real_spec_closed
end Detector.Spectral
