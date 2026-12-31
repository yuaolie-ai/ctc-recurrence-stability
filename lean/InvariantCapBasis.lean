import InvariantCapBlock

/-! Extend the maximal-family argument of CompactSpectrum. Only the nonzero
weight eigenspaces need common eigenvectors. The kernel remains arbitrary. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
namespace Detector.Marginal
open Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {A : H →L[ℂ] H} {K : Submodule ℂ H} {U : H ≃ₗᵢ[ℂ] H}

private def surface (V : H ≃ₗᵢ[ℂ] H) (A : H →L[ℂ] H) (s : Set H) : Prop :=
  (∀ x ∈ s, ∃ a : ℝ, 0 ≤ a ∧ A x = (a:ℂ) • x ∧ (a ≠ 0 → ∃ z : ℂ, V x = z • x)) ∧
    Orthonormal ℂ (Subtype.val : s → H)

private theorem max_surface (U : H ≃ₗᵢ[ℂ] H) (A : H →L[ℂ] H) :
    ∃ s : Set H, Maximal (surface U A) s := by
  classical
  apply zorn_subset {s | surface U A s}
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

private theorem invariant_complement {s : Set H} (hf : surface U A s)
    (hs : ∀ v u, ⟪A v,u⟫ = ⟪v,A u⟫) :
    ∀ v ∈ (Submodule.span ℂ s)ᗮ, A v ∈ (Submodule.span ℂ s)ᗮ := by
  intro v hv
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro u hu
  rw [← hs]
  apply hv
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,_,ha,_⟩ := hf.1 x hx
    rw [ha]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

private theorem simultaneous (hc : SeqCompactOp A) (hs : ∀ v u, ⟪A v,u⟫ = ⟪v,A u⟫)
    (hp : ∀ v, 0 ≤ (⟪v,A v⟫).re) (hu : ∀ x, U (A x) = A (U x))
    {s : Set H} (hf : surface U A s) (hne : (Submodule.span ℂ s)ᗮ ≠ ⊥) :
    ∃ v ∈ (Submodule.span ℂ s)ᗮ, ‖v‖ = 1 ∧ ∃ a : ℝ, 0 ≤ a ∧ A v = (a:ℂ) • v ∧
      (a ≠ 0 → ∃ z : ℂ, U v = z • v) := by
  let M := (Submodule.span ℂ s)ᗮ
  have hm : IsClosed (M : Set H) := Submodule.isClosed_orthogonal _
  have hc' : CompactAlong A M := fun x _ hx => hc x hx
  obtain ⟨v,hv,hv1,a,ha,he⟩ := restricted_eigen hc' hs hp hm
    (invariant_complement hf hs) hne
  by_cases hz : a = 0
  · exact ⟨v,hv,hv1,a,ha,he,fun h => (h hz).elim⟩
  have hn := Complex.ofReal_ne_zero.mpr hz
  let L : Submodule ℂ H :=
    { carrier := {x | x ∈ M ∧ A x = (a:ℂ) • x}
      zero_mem' := ⟨M.zero_mem,by simp⟩
      add_mem' := by
        rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
        exact ⟨M.add_mem hx hy,by rw [map_add,hx',hy',smul_add]⟩
      smul_mem' := by
        rintro z x ⟨hx,hx'⟩
        exact ⟨M.smul_mem z hx,by rw [map_smul,hx',smul_comm]⟩ }
  have hclosed : IsClosed (L : Set H) :=
    hm.inter (isClosed_eq A.continuous (continuous_const.smul continuous_id))
  have hne' : L ≠ ⊥ := by
    intro hh
    have hL : v ∈ L := ⟨hv,he⟩
    rw [hh,Submodule.mem_bot] at hL
    simp [hL] at hv1
  have comp (B : H →L[ℂ] H) : CompactAlong B L := by
    intro x hx hx'
    obtain ⟨y,φ,hφ,hlim⟩ := hc x hx'
    refine ⟨B ((a:ℂ)⁻¹ • y),φ,hφ,?_⟩
    apply ((B.continuous.tendsto _).comp (hlim.const_smul (a:ℂ)⁻¹)).congr'
    refine Eventually.of_forall fun n => ?_
    change B ((a:ℂ)⁻¹ • A (x (φ n))) = B (x (φ n))
    rw [(hx _).2,inv_smul_smul₀ hn]
  have mem (w : H) (hw : A w = (a:ℂ) • w)
      (ho : ∀ x ∈ s, ∀ z : ℂ, U x = z • x → ⟪x,w⟫ = 0) : w ∈ L := by
    refine ⟨(Submodule.mem_orthogonal _ _).mpr ?_,hw⟩
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b,_,hb,hu'⟩ := hf.1 y hy
      by_cases hb' : b = 0
      · have hh := hs y w
        rw [hb,hb',Complex.ofReal_zero,zero_smul,inner_zero_left,hw,inner_smul_right] at hh
        exact (mul_eq_zero.mp hh.symm).resolve_left hn
      obtain ⟨z,hz⟩ := hu' hb'
      exact ho y hy z hz
    | zero => simp
    | add y z _ _ hy hz => rw [inner_add_left,hy,hz,add_zero]
    | smul z y _ hy => rw [inner_smul_left,hy,mul_zero]
  have hU (x : H) (hx : x ∈ L) : U x ∈ L := by
    apply mem _ (by rw [← hu,(hx).2,map_smul])
    intro y hy z hy'
    by_cases he' : z = 0
    · rw [he',zero_smul] at hy'
      have hy0 := U.injective (hy'.trans (map_zero U).symm)
      rw [hy0,inner_zero_left]
    have hh := U.inner_map_map y x
    rw [hy',inner_smul_left,(Submodule.mem_orthogonal _ _).mp hx.1 y
      (Submodule.subset_span hy)] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by simpa using he')
  have hV (x : H) (hx : x ∈ L) : U.symm x ∈ L := by
    apply mem
    · apply U.injective
      rw [hu,map_smul,U.apply_symm_apply,hx.2]
    intro y hy z hy'
    rw [← U.inner_map_eq_flip,hy',inner_smul_left,
      (Submodule.mem_orthogonal _ _).mp hx.1 y (Submodule.subset_span hy),mul_zero]
  obtain ⟨w,hw,hw1,hwe⟩ := unit_on_block comp hclosed hne' hU hV
  exact ⟨w,hw.1,hw1,a,ha,hw.2,fun _ => hwe⟩

private theorem zero_complement (hc : SeqCompactOp A) (hu : ∀ x, U (A x) = A (U x))
    (hs : ∀ v u, ⟪A v,u⟫ = ⟪v,A u⟫) (hp : ∀ v, 0 ≤ (⟪v,A v⟫).re)
    {s : Set H} (hm : Maximal (surface U A) s) :
    (Submodule.span ℂ s)ᗮ = ⊥ := by
  classical
  by_contra hne
  obtain ⟨v,hv,hv1,he⟩ := simultaneous hc hs hp hu hm.1 hne
  have hl (x : H) (hx : x ∈ s) : ⟪x,v⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hv x (Submodule.subset_span hx)
  have hr (x : H) (hx : x ∈ s) : ⟪v,x⟫ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp hv x (Submodule.subset_span hx)
  have hself : ⟪v,v⟫ = 1 := by rw [inner_self_eq_norm_sq_to_K,hv1]; simp
  have hne' : v ∉ s := fun h => one_ne_zero (hself.symm.trans (hl _ h))
  have hdiff (x : H) (hx : x ∈ s) : v ≠ x := by
    rintro rfl
    exact hne' hx
  have ho : surface U A (insert v s) := by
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


theorem branch_diagonal [CompleteSpace H] (hR : BranchState U A) :
    ∃ (s : Set H) (b : HilbertBasis s ℂ H) (a : s → ℝ),
      (∀ i, 0 ≤ a i) ∧ (∀ i, A (b i) = (a i:ℂ) • b i) ∧
      ∀ i, a i ≠ 0 → ∃ z : ℂ, U (b i) = z • b i := by
  obtain ⟨_,f,_⟩ := exists_hilbertBasis ℂ H
  obtain ⟨hs,hp,_⟩ := (density_iff f).mpr hR.1
  have hc : SeqCompactOp A := dual_compact f A (fun X hX => (state_trace_bound f hR.1 X hX).1)
  obtain ⟨s,hm⟩ := max_surface U A
  have ho : (Submodule.span ℂ (Set.range (Subtype.val : s → H)))ᗮ = ⊥ := by
    rw [Subtype.range_coe]
    exact zero_complement hc hR.2 hs hp hm
  choose a ha he hu using fun i : s => hm.1.1 i i.property
  refine ⟨s,HilbertBasis.mkOfOrthogonalEqBot hm.1.2 ho,a,ha,?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact ⟨he,hu⟩

#print axioms branch_diagonal
end Detector.Marginal
