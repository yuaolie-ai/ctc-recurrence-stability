import TwoLimits

/-! From a unit diagonal sum and a self-adjoint square root to a countable
ensemble. The Hilbert basis may be uncountable and lie in any universe. -/
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
namespace Detector.Return

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : H →L[ℂ] H} {ι : Type*}

private theorem normed_ray (x v : H) (hn : ‖x‖ ≠ 0) :
    let e := (‖x‖ : ℂ)⁻¹ • x
    ((‖x‖^2 : ℝ) : ℂ) • (⟪e,v⟫ • e) = ⟪x,v⟫ • x := by
  have hk : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  dsimp only
  rw [inner_smul_left,map_inv₀,Complex.conj_ofReal,Complex.ofReal_pow,smul_smul,smul_smul]
  congr 1
  field_simp
  ring

private theorem reindex {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {p : ι → ℝ} {g : ι → M} {x : M} (hg : HasSum g x)
    (hs : Function.support g ⊆ Function.support p)
    {κ : Type} (a : κ ≃ Function.support p) :
    HasSum (fun k => g (a k).val) x := by
  have h := (hasSum_subtype_iff_of_support_subset hs).mpr hg
  exact (a.hasSum_iff (f := g ∘ Subtype.val)).mpr h

private theorem state_of_ensemble (hσ : ∀ v u, ⟪σ v,u⟫ = ⟪v,σ u⟫)
    (x : ι → H) (hp : HasSum (fun i => ‖x i‖^2) 1)
    (hg : ∀ v, HasSum (fun i => ⟪x i,v⟫ • x i) (σ v)) : NormalState σ := by
  let p := fun i => ‖x i‖^2
  letI : Countable (Function.support p) := hp.summable.countable_support.to_subtype
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat (Function.support p)
  let a := (Equiv.ofInjective f hf).symm
  let j : Set.range f → ι := fun k => (a k).val
  have hn (k : Set.range f) : ‖x (j k)‖ ≠ 0 := by
    have hk : p (j k) ≠ 0 := (a k).property
    exact fun hz => hk (by simp [p,hz])
  let e := fun k => (‖x (j k)‖ : ℂ)⁻¹ • x (j k)
  refine ⟨hσ,Set.range f,inferInstance,fun k => p (j k),e,fun k => sq_nonneg ‖x (j k)‖,
    reindex (p := p) hp (Set.Subset.refl _) a,?_,?_⟩
  · intro k
    dsimp only [e]
    rw [norm_smul,norm_inv,Complex.norm_real,norm_norm,inv_mul_cancel₀ (hn k)]
  intro v
  have hs : Function.support (fun i => ⟪x i,v⟫ • x i) ⊆ Function.support p := by
    intro i hi
    change ⟪x i,v⟫ • x i ≠ 0 at hi
    change ‖x i‖^2 ≠ 0
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr fun hz => hi (by simp [hz]))
  exact (reindex (hg v) hs a).congr_fun fun k => normed_ray (x (j k)) v (hn k)

theorem normalState_of_basis (b : HilbertBasis ι ℂ H)
    (ht : HasSum (fun i => (⟪b i,σ (b i)⟫).re) 1)
    (root : ∃ R : H →L[ℂ] H, (∀ v u, ⟪R v,u⟫ = ⟪v,R u⟫) ∧ ∀ v, R (R v) = σ v) :
    NormalState σ := by
  obtain ⟨R,hR,h⟩ := root
  have hσ : ∀ v u, ⟪σ v,u⟫ = ⟪v,σ u⟫ := fun v u => by rw [← h,← h,hR,hR]
  let x := fun i => R (b i)
  let p := fun i => ‖x i‖^2
  have hp : HasSum p 1 := by
    apply ht.congr_fun
    intro i
    change ‖R (b i)‖^2 = _
    rw [← h,← hR]
    exact norm_sq_eq_re_inner (𝕜 := ℂ) _
  apply state_of_ensemble hσ x hp
  intro v
  let g := fun i => ⟪x i,v⟫ • x i
  show HasSum g (σ v)
  rw [← h]
  apply (R.hasSum (b.hasSum_repr (R v))).congr_fun
  intro i
  dsimp only [g,x]
  rw [map_smul,HilbertBasis.repr_apply_apply,hR]

#print axioms normalState_of_basis
end Detector.Return
