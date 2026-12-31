import SingularGap

/-! The competitors are precisely positive trace-class states of trace one.
Trace-class membership of every difference is obtained before evaluating a norm. -/
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {κ : Type*} (b : HilbertBasis κ ℂ H)
    {σ ρ : H →L[ℂ] H}

omit [CompleteSpace H] in
theorem state_trace_bound (h : NormalState σ) (A : H →L[ℂ] H) (hA : ‖A‖ ≤ 1) :
    Summable (fun i => ⟪b i,A (σ (b i))⟫) ∧ ‖∑' i, ⟪b i,A (σ (b i))⟫‖ ≤ 1 := by
  obtain ⟨_,ι,_,p,e,hp,hs,he,hv⟩ := h
  have hm := trace_pairing b hp hs he hv A hA
  refine ⟨hm.summable,?_⟩
  rw [hm.tsum_eq]
  apply (trace_sum hp hs he A hA).hasSum.norm_le_of_bounded hs
  intro i
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp i)]
  refine mul_le_of_le_one_right (hp i) ((norm_inner_le_norm _ _).trans ?_)
  rw [he,one_mul]
  exact (A.le_opNorm _).trans (by rw [he,mul_one]; exact hA)

theorem mixed_difference (hρ : NormalState ρ) (hσ : NormalState σ) :
    TraceClass (ρ - σ) := by
  obtain ⟨_,a,_⟩ := exists_hilbertBasis ℂ H
  apply (trace_class_iff a _).mpr
  refine ⟨2,?_⟩
  rintro _ ⟨A,hA,rfl⟩
  obtain ⟨h₁,h₂⟩ := state_trace_bound a hρ A hA
  obtain ⟨h₃,h₄⟩ := state_trace_bound a hσ A hA
  simp only [ContinuousLinearMap.sub_apply,map_sub,inner_sub_right]
  rw [h₁.tsum_sub h₃]
  exact (norm_sub_le _ _).trans (by linarith)

theorem density_singular_iff : IsDensity b σ ↔
    (∀ v u, ⟪σ v,u⟫ = ⟪v,σ u⟫) ∧ (∀ v, 0 ≤ (⟪v,σ v⟫).re) ∧ HasSingularSum σ 1 := by
  constructor
  · intro hd
    have ht : TraceClass σ := by
      apply (trace_class_iff b _).mpr
      refine ⟨1,?_⟩
      rintro _ ⟨A,hA,rfl⟩
      exact (state_trace_bound b ((density_iff b).mp hd) A hA).2
    obtain ⟨r,S,e,s,h,hs⟩ := ht
    have hm : IsModulus σ σ := ⟨hd.1,hd.2.1,fun _ _ => rfl⟩
    have hx := Complex.hasSum_re (h.modulus_trace hs.summable hm b)
    rw [Complex.ofReal_re] at hx
    refine ⟨hd.1,hd.2.1,S,e,s,h,?_⟩
    exact (hx.unique hd.2.2) ▸ hs.summable.hasSum
  · rintro ⟨ha,hp,_,_,_,h,hs⟩
    have hm : IsModulus σ σ := ⟨ha,hp,fun _ _ => rfl⟩
    have hx := Complex.hasSum_re (h.modulus_trace hs.summable hm b)
    rw [Complex.ofReal_re,hs.tsum_eq] at hx
    exact ⟨ha,hp,hx⟩

#print axioms state_trace_bound
#print axioms mixed_difference
#print axioms density_singular_iff
end Detector.Return
