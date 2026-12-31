import OptimalCertificate

/-! Localize the norm-attainment proof of CompactSpectrum to a subspace
on whose unit ball the image has convergent subsequences. This allows the
second operator to be noncompact on the ambient Hilbert space. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
namespace Detector.Marginal
open Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {A : H →L[ℂ] H} {K : Submodule ℂ H} {U : H ≃ₗᵢ[ℂ] H}

def CompactAlong (A : H →L[ℂ] H) (K : Submodule ℂ H) : Prop :=
  ∀ x : ℕ → H, (∀ n, x n ∈ K) → (∀ n, ‖x n‖ ≤ 1) →
    ∃ (y : H) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => A (x (φ n))) atTop (𝓝 y)

private theorem norm_point (hc : CompactAlong A K)
    (hs : ∀ v u, ⟪A v,u⟫ = ⟪v,A u⟫)
    (hk : IsClosed (K : Set H)) (hi : ∀ x ∈ K, A x ∈ K) :
    ∃ y ∈ K, ‖A y‖ = ‖y‖^2 ∧ ∀ x ∈ K, ‖A x‖ ≤ ‖y‖ * ‖x‖ := by
  let S : Set ℝ := {r | ∃ x ∈ K, ‖x‖ ≤ 1 ∧ ‖A x‖ = r}
  have hne : S.Nonempty := ⟨_,0,K.zero_mem,by simp,rfl⟩
  have hb : BddAbove S := by
    refine ⟨‖A‖,?_⟩
    rintro r ⟨v,_,hv,rfl⟩
    exact (A.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  obtain ⟨u,_,hu,hv⟩ := exists_seq_tendsto_sSup hne hb
  change ∀ n, ∃ x ∈ K, ‖x‖ ≤ 1 ∧ ‖A x‖ = u n at hv
  choose x hx hx1 hx2 using hv
  obtain ⟨y,φ,hφ,ht⟩ := hc x hx hx1
  have hy : y ∈ K := hk.mem_of_tendsto ht (Eventually.of_forall fun n => hi _ (hx (φ n)))
  have hn : ‖y‖ = sSup S := by
    apply tendsto_nhds_unique ht.norm
    exact (hu.comp hφ.tendsto_atTop).congr (fun n => (hx2 (φ n)).symm)
  have hbound (v : H) (hv : v ∈ K) : ‖A v‖ ≤ ‖y‖ * ‖v‖ := by
    by_cases h : v = 0
    · simp [h]
    have hh : ‖A ((‖v‖ : ℂ)⁻¹ • v)‖ ≤ sSup S :=
      le_csSup hb ⟨_,K.smul_mem _ hv,(norm_smul_inv_norm (𝕜 := ℂ) h).le,rfl⟩
    rw [← hn,map_smul,norm_smul,norm_inv,Complex.norm_real,norm_norm,
      ← div_eq_inv_mul] at hh
    exact (div_le_iff₀ (norm_pos_iff.mpr h)).mp hh
  refine ⟨y,hy,le_antisymm (by simpa [sq] using hbound y hy) ?_,hbound⟩
  have ht' : Tendsto (fun n => ‖⟪y,A (x (φ n))⟫‖) atTop (𝓝 ‖⟪y,y⟫‖) :=
    (((innerSL ℂ y).continuous.tendsto y).comp ht).norm
  have hl : ‖⟪y,y⟫‖ ≤ ‖A y‖ := by
    apply le_of_tendsto ht'
    refine Eventually.of_forall fun n => ?_
    rw [← hs]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hx1 (φ n)))
  rw [inner_self_eq_norm_sq_to_K,norm_pow] at hl
  change ‖(‖y‖:ℂ)‖^2 ≤ ‖A y‖ at hl
  rwa [Complex.norm_real,norm_norm] at hl

private theorem norm_eigen_square (hs : ∀ v u, ⟪A v,u⟫ = ⟪v,A u⟫)
    {y : H} (hn : ‖A y‖ = ‖y‖^2) (hb : ‖A (A y)‖ ≤ ‖y‖ * ‖A y‖) :
    A (A y) = ((‖y‖^2 : ℝ) : ℂ) • y := by
  have hz : ‖A (A y) - ((‖y‖^2 : ℝ) : ℂ) • y‖^2 ≤ 0 := by
    rw [norm_sub_sq (𝕜 := ℂ),inner_smul_right,hs,norm_smul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    rw [RCLike.re_to_complex,Complex.re_ofReal_mul]
    have he : (⟪A y,A y⟫).re = ‖A y‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    rw [he,hn]
    rw [hn] at hb
    have hb' := pow_le_pow_left₀ (norm_nonneg _) hb 2
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm hz (sq_nonneg _))))

theorem restricted_eigen (hc : CompactAlong A K)
    (hs : ∀ v u, ⟪A v,u⟫ = ⟪v,A u⟫) (hp : ∀ v, 0 ≤ (⟪v,A v⟫).re)
    (hk : IsClosed (K : Set H)) (hi : ∀ x ∈ K, A x ∈ K) (hne : K ≠ ⊥) :
    ∃ v ∈ K, ‖v‖ = 1 ∧ ∃ a : ℝ, 0 ≤ a ∧ A v = (a : ℂ) • v := by
  obtain ⟨y,hy,hn,hb⟩ := norm_point hc hs hk hi
  have hv : ∃ v ∈ K, v ≠ 0 ∧ ∃ a : ℝ, 0 ≤ a ∧ A v = (a : ℂ) • v := by
    by_cases h : y = 0
    · obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have he := hb v hv
      rw [h,norm_zero,zero_mul] at he
      exact ⟨v,hv,hv0,0,le_rfl,by simp [norm_le_zero_iff.mp he]⟩
    have he := norm_eigen_square hs hn (hb _ (hi _ hy))
    refine ⟨A y + (‖y‖:ℂ) • y,K.add_mem (hi _ hy) (K.smul_mem _ hy),?_,
      ‖y‖,norm_nonneg _,?_⟩
    · have hpos : 0 < (⟪y,A y + (‖y‖:ℂ) • y⟫).re := by
        rw [inner_add_right,inner_smul_right,Complex.add_re,Complex.re_ofReal_mul]
        have hn' : (⟪y,y⟫).re = ‖y‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
        rw [hn']
        exact add_pos_of_nonneg_of_pos (hp _) (mul_pos (norm_pos_iff.mpr h)
          (pow_pos (norm_pos_iff.mpr h) 2))
      intro hh
      rw [hh] at hpos
      simp at hpos
    · rw [map_add,map_smul,he,Complex.ofReal_pow,sq,smul_add,smul_smul,add_comm]
  obtain ⟨v,hv,hv0,a,ha,he⟩ := hv
  exact ⟨(‖v‖:ℂ)⁻¹ • v,K.smul_mem _ hv,norm_smul_inv_norm (𝕜 := ℂ) hv0,a,ha,
    by rw [map_smul,he,smul_comm]⟩

#print axioms restricted_eigen
end Detector.Marginal
