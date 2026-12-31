import AffineEvolutionDomain

/-! Strong comparison of the groups of commuting bounded symmetric
operators. Differentiating a scalar pairing avoids assuming operator-norm
differentiability of the groups. -/
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Stone
open Detector.Generator Detector.General.Affine
set_option maxHeartbeats 1200000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem stationary :
    Autonomous (fun _ y => y = 0) (fun _ => LinearIsometryEquiv.refl ℂ H) := by
  refine ⟨fun _ => rfl,fun _ _ _ => rfl,fun _ => continuous_const,fun x y => ?_⟩
  change y = 0 ↔ HasDerivAt (fun _ : ℝ => x) (-Complex.I • y) 0
  constructor
  · rintro rfl
    rw [smul_zero]
    exact hasDerivAt_const _ _
  · intro h
    have ht := h.unique (hasDerivAt_const (0:ℝ) x)
    exact (smul_eq_zero.mp ht).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)

theorem bounded_group [CompleteSpace H] (A : H →L[ℂ] H)
    (hs : ∀ x y, ⟪x,A y⟫ = ⟪A x,y⟫) :
    ∃! U, Autonomous (fun x y => y = A x) U := by
  simpa only [sub_eq_zero] using perturbed_unique stationary A hs

variable {U V : ℝ → H ≃ₗᵢ[ℂ] H} {A B : H →L[ℂ] H}

theorem bounded_orbit (hU : Autonomous (fun x y => y = A x) U) (x : H) (t : ℝ) :
    HasDerivAt (fun r => U r x) (-Complex.I • A (U t x)) t := by
  obtain ⟨hc,hd⟩ := hU.domain (x := x) (y := A x) rfl t
  rw [hc] at hd
  exact hd

/-- Conservation of the cross pairing gives commutation with every
bounded operator in the commutant of the generator. -/
theorem bounded_commutes (hU : Autonomous (fun x y => y = A x) U)
    (hs : ∀ x y, ⟪x,A y⟫ = ⟪A x,y⟫) (hc : ∀ x, A (B x) = B (A x))
    (x : H) (t : ℝ) : B (U t x) = U t (B x) := by
  apply ext_inner_right ℂ
  intro y
  obtain ⟨v,rfl⟩ := (U t).surjective y
  have hd (s : ℝ) : HasDerivAt (fun r => ⟪B (U r x),U r v⟫) 0 s := by
    have h₁ : HasDerivAt (fun r => B (U r x)) (B (-Complex.I • A (U s x))) s :=
      (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (bounded_orbit hU x s)
    rw [map_smul,← hc] at h₁
    simpa only [hs,sub_self,mul_zero] using pairing_zero h₁ (bounded_orbit hU v s)
  rw [LinearIsometryEquiv.inner_map_map]
  simpa only [hU.zero] using is_const_of_deriv_eq_zero
    (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) t 0

theorem bounded_pair_estimate (hU : Autonomous (fun x y => y = A x) U)
    (hV : Autonomous (fun x y => y = B x) V)
    (hs : ∀ x y, ⟪x,A y⟫ = ⟪A x,y⟫) (hs' : ∀ x y, ⟪x,B y⟫ = ⟪B x,y⟫)
    (hc : ∀ x, A (B x) = B (A x)) (t : ℝ) (x y : H) :
    ‖⟪U t x - V t x,y⟫‖ ≤ |t| * ‖A x - B x‖ * ‖y‖ := by
  obtain ⟨v,rfl⟩ := (V t).surjective y
  let f := fun r => ⟪U r x,V r v⟫
  let df := fun r => Complex.I * ⟪U r (A x - B x),V r v⟫
  have hd (r : ℝ) : HasDerivAt f (df r) r := by
    have h := pairing_zero (bounded_orbit hU x r) (bounded_orbit hV v r)
    rw [hs',← inner_sub_left,bounded_commutes hU hs hc,
      bounded_commutes hU hs (B := A) (fun _ => rfl),← map_sub] at h
    exact h
  have hb (r : ℝ) : ‖df r‖ ≤ ‖A x - B x‖ * ‖v‖ := by
    dsimp only [df]
    rw [norm_mul,Complex.norm_I,one_mul]
    simpa only [LinearIsometryEquiv.norm_map] using
      norm_inner_le_norm (𝕜 := ℂ) (U r (A x - B x)) (V r v)
  have he := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (hd r).hasDerivWithinAt) (fun r _ => hb r) (Set.mem_univ (0:ℝ)) (Set.mem_univ t)
  rw [inner_sub_left,LinearIsometryEquiv.inner_map_map,LinearIsometryEquiv.norm_map]
  simp only [f,hU.zero,hV.zero,sub_zero,Real.norm_eq_abs] at he
  exact he.trans_eq (by ring)

theorem bounded_comparison [CompleteSpace H] (A : ℕ → H →L[ℂ] H)
    (hs : ∀ n x y, ⟪x,A n y⟫ = ⟪A n x,y⟫)
    (hc : ∀ n m x, A n (A m x) = A m (A n x)) :
    ∃ U : ℕ → ℝ → H ≃ₗᵢ[ℂ] H, (∀ n, Autonomous (fun x y => y = A n x) (U n)) ∧
      ∀ n m t x, ‖U n t x - U m t x‖ ≤ |t| * ‖A n x - A m x‖ := by
  choose U hU using fun n => (bounded_group (A n) (hs n)).exists
  refine ⟨U,hU,fun n m t x => ?_⟩
  let y := U n t x - U m t x
  have he := bounded_pair_estimate (hU n) (hU m) (hs n) (hs m) (hc n m) t x y
  change ‖⟪y,y⟫‖ ≤ _ at he
  have hsq : ‖y‖ * ‖y‖ ≤ |t| * ‖A n x - A m x‖ * ‖y‖ := by
    rw [← pow_two,norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans he)
  by_cases hy : y = 0
  · change ‖y‖ ≤ _
    rw [hy,norm_zero]
    positivity
  exact le_of_mul_le_mul_right hsq (norm_pos_iff.mpr hy)

#print axioms bounded_group
#print axioms bounded_orbit
#print axioms bounded_commutes
#print axioms bounded_pair_estimate
#print axioms bounded_comparison
end Detector.Stone
