import CompactDef

/-! Diagonalization of a sequentially compact positive operator.
On each invariant closed subspace the operator norm is attained:
for a maximizing sequence xₙ, take a limit y of A xₙ, then use
symmetry to see that ‖A y‖ = ‖y‖². This avoids any separability
or spectral theorem assumption. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {A : H →L[ℂ] H} {K : Submodule ℂ H}

private theorem norm_point (hc : SeqCompactOp A)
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
  obtain ⟨y,φ,hφ,ht⟩ := hc x hx1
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

private theorem invariant_eigen (hc : SeqCompactOp A)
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

private def positiveFamily (A : H →L[ℂ] H) (s : Set H) : Prop :=
  (∀ x ∈ s, ∃ a : ℝ, 0 ≤ a ∧ A x = (a:ℂ) • x) ∧
    Orthonormal ℂ (Subtype.val : s → H)

private theorem maximal_positiveFamily (A : H →L[ℂ] H) :
    ∃ s : Set H, Maximal (positiveFamily A) s := by
  classical
  apply zorn_subset {s | positiveFamily A s}
  intro c hc hch
  refine ⟨⋃₀ c,⟨?_,orthonormal_subtype_iff_ite.mpr ?_⟩,fun _ h => Set.subset_sUnion_of_mem h⟩
  · intro x hx
    obtain ⟨s,hs,hxs⟩ := Set.mem_sUnion.mp hx
    exact (hc hs).1 x hxs
  · intro x hx y hy
    obtain ⟨s,hs,hxs⟩ := Set.mem_sUnion.mp hx
    obtain ⟨t,ht,hyt⟩ := Set.mem_sUnion.mp hy
    obtain ⟨u,hu,hsu,htu⟩ := hch.directedOn s hs t ht
    exact orthonormal_subtype_iff_ite.mp (hc hu).2 x (hsu hxs) y (htu hyt)

private theorem invariant_complement {s : Set H} (hf : positiveFamily A s)
    (hs : ∀ v u, ⟪A v,u⟫ = ⟪v,A u⟫) :
    ∀ v ∈ (Submodule.span ℂ s)ᗮ, A v ∈ (Submodule.span ℂ s)ᗮ := by
  intro v hv
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro u hu
  rw [← hs]
  apply hv
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,_,ha⟩ := hf.1 x hx
    rw [ha]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

private theorem zero_complement (hc : SeqCompactOp A)
    (hs : ∀ v u, ⟪A v,u⟫ = ⟪v,A u⟫) (hp : ∀ v, 0 ≤ (⟪v,A v⟫).re)
    {s : Set H} (hm : Maximal (positiveFamily A) s) :
    (Submodule.span ℂ s)ᗮ = ⊥ := by
  classical
  by_contra hne
  obtain ⟨v,hv,hv1,he⟩ := invariant_eigen hc hs hp
    (Submodule.isClosed_orthogonal _) (invariant_complement hm.1 hs) hne
  have hl (x : H) (hx : x ∈ s) : ⟪x,v⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hv x (Submodule.subset_span hx)
  have hr (x : H) (hx : x ∈ s) : ⟪v,x⟫ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp hv x (Submodule.subset_span hx)
  have hself : ⟪v,v⟫ = 1 := by rw [inner_self_eq_norm_sq_to_K,hv1]; simp
  have hne' : v ∉ s := fun h => one_ne_zero (hself.symm.trans (hl _ h))
  have hdiff (x : H) (hx : x ∈ s) : v ≠ x := by
    rintro rfl
    exact hne' hx
  have ho : positiveFamily A (insert v s) := by
    refine ⟨?_,orthonormal_subtype_iff_ite.mpr ?_⟩
    · rintro x (rfl|hx)
      · exact he
      · exact hm.1.1 x hx
    · rintro x (rfl|hx) y (rfl|hy)
      · rw [if_pos rfl,hself]
      · rw [hr _ hy,if_neg (hdiff _ hy)]
      · rw [hl _ hx,if_neg (hdiff _ hx).symm]
      · exact orthonormal_subtype_iff_ite.mp hm.1.2 _ hx _ hy
  exact hne' (hm.2 ho (Set.subset_insert v s) (Set.mem_insert v s))

/-- A positive compact operator has a full orthonormal eigenbasis, including
its kernel. No assumptions on multiplicities or dimension are needed. -/
theorem positive_diagonal [CompleteSpace H] (hc : SeqCompactOp A)
    (hs : ∀ v u, ⟪A v,u⟫ = ⟪v,A u⟫) (hp : ∀ v, 0 ≤ (⟪v,A v⟫).re) :
    ∃ (s : Set H) (b : HilbertBasis s ℂ H) (a : s → ℝ),
      (∀ i, 0 ≤ a i) ∧ ∀ i, A (b i) = (a i:ℂ) • b i := by
  obtain ⟨s,hm⟩ := maximal_positiveFamily A
  have ho : (Submodule.span ℂ (Set.range (Subtype.val : s → H)))ᗮ = ⊥ := by
    rw [Subtype.range_coe]
    exact zero_complement hc hs hp hm
  choose a ha he using fun i : s => hm.1.1 i i.property
  refine ⟨s,HilbertBasis.mkOfOrthogonalEqBot hm.1.2 ho,a,ha,?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact he

#print axioms positive_diagonal
end Detector.Return
end
