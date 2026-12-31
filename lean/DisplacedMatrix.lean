import UnboundedFamily

/-! A calculation for the mixed longitudinal/transverse model.
The sandwich Weyl identity, coherent overlap and field-generator
derivative are explicit input identities of the Fock representation. -/
open Filter Topology Detector.Return
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Instability
variable {K F : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Differentiate the coherent overlap between one particle and the
translated vacuum. The inner product is linear in the second variable. -/
theorem overlap_deriv (d g f : K) (hr : ⟪d,g⟫ = ⟪g,d⟫) :
    let y := fun t : ℝ => -d + (t:ℂ) • (Complex.I • g) + -d
    HasDerivAt (fun t : ℝ => Complex.exp (-⟪y t,y t⟫ / 2) * ⟪f,y t⟫)
      (Complex.I * (Complex.exp (-2 * ⟪d,d⟫) * ⟪f,g⟫)) 0 := by
  intro y
  have hi : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).ofReal_comp
  have hy : HasDerivAt y (Complex.I • g) 0 := by
    simpa only [y,one_smul] using ((hi.smul_const (Complex.I • g)).const_add (-d)).add_const (-d)
  have hz : y 0 = -d + -d := by simp [y]
  have h1 : HasDerivAt (fun t : ℝ => ⟪y t,y t⟫) 0 0 := by
    convert hy.inner ℂ hy using 1
    rw [hz]
    simp only [inner_add_right,inner_add_left,inner_neg_left,inner_neg_right,inner_smul_left,
      inner_smul_right,Complex.conj_I,hr]
    ring
  have h2 := (hasDerivAt_const (0:ℝ) f).inner ℂ hy
  have he : -⟪y 0,y 0⟫ / 2 = -2 * ⟪d,d⟫ := by
    rw [hz]
    simp only [inner_add_right,inner_add_left,inner_neg_left,inner_neg_right]
    ring
  convert ((h1.neg.div_const 2).cexp.mul h2) using 1
  simp only [he,inner_zero_left,zero_add,neg_zero,zero_div,mul_zero,inner_smul_right]
  ring

/-- A translated field connects the oppositely displaced spin sectors.
No nonvanishing matrix element of the *translated* field is assumed. -/
theorem displaced_matrix (W : K → F ≃ₗᵢ[ℂ] F) (vac one u : F) (d g f : K)
    (sand : ∀ x y : K, W x (W y (W x vac)) = W (x + y + x) vac)
    (coh : ∀ y : K, ⟪one,W y vac⟫ = Complex.exp (-⟪y,y⟫ / 2) * ⟪f,y⟫)
    (gen : HasDerivAt (fun t : ℝ => W ((t:ℂ) • (Complex.I • g)) (W (-d) vac))
      (Complex.I • u) 0) (hr : ⟪d,g⟫ = ⟪g,d⟫) :
    ⟪(W (-d)).symm one,u⟫ = Complex.exp (-2 * ⟪d,d⟫) * ⟪f,g⟫ := by
  have hd := (hasDerivAt_const (0:ℝ) ((W (-d)).symm one)).inner ℂ gen
  simp only [inner_zero_left,zero_add,add_zero,inner_smul_right] at hd
  have hm (x : F) : ⟪(W (-d)).symm one,x⟫ = ⟪one,W (-d) x⟫ := by
    rw [(W (-d)).symm.inner_map_eq_flip, LinearIsometryEquiv.symm_symm]
  have he (t : ℝ) :
      ⟪(W (-d)).symm one,W ((t:ℂ) • (Complex.I • g)) (W (-d) vac)⟫ =
        Complex.exp (-⟪-d + (t:ℂ) • (Complex.I • g) + -d,-d + (t:ℂ) • (Complex.I • g) + -d⟫ / 2) *
          ⟪f,-d + (t:ℂ) • (Complex.I • g) + -d⟫ := by
    rw [hm,sand,coh]
  simp_rw [he] at hd
  exact mul_left_cancel₀ Complex.I_ne_zero (hd.unique (overlap_deriv d g f hr))

/-- A transverse field direction supplies the required witness. -/
theorem mixed_family {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {κ : Type*} (basis : HilbertBasis κ ℂ H)
    (W : K → F ≃ₗᵢ[ℂ] F) (vac one u : F) (d g f : K)
    (sand : ∀ x y : K, W x (W y (W x vac)) = W (x + y + x) vac)
    (coh : ∀ y : K, ⟪one,W y vac⟫ = Complex.exp (-⟪y,y⟫ / 2) * ⟪f,y⟫)
    (gen : HasDerivAt (fun t : ℝ => W ((t:ℂ) • (Complex.I • g)) (W (-d) vac))
      (Complex.I • u) 0) (hr : ⟪d,g⟫ = ⟪g,d⟫) (hg : ⟪f,g⟫ ≠ 0)
    (spin : F →ₗᵢ[ℂ] H) {a b : H} {T : ℝ} {Va Vb : P →L[ℝ] H}
    {R : P → ℝ → H ≃ₗᵢ[ℂ] H} (p₀ : P)
    (hground : b = spin ((W (-d)).symm one)) (hflip : Va p₀ = spin u)
    (h0 : ∀ p x, R p 0 x = x) (hT : 0 < T)
    (hna : ‖a‖ = 1) (hnb : ‖b‖ = 1) (hba : ⟪b, a⟫ = 0)
    (ha : ∀ p t, HasDerivAt (fun s => R p s a) (-Complex.I • R p t (Va p)) t)
    (hb : ∀ p t, HasDerivAt (fun s => R p s b) (-Complex.I • R p t (Vb p)) t)
    :
    ⟪b, Va p₀⟫ = Complex.exp (-2 * ⟪d,d⟫) * ⟪f,g⟫ ∧
    IsOpen {V | ⟪b, Va V⟫ ≠ 0} ∧ Dense {V | ⟪b, Va V⟫ ≠ 0} ∧
    ∀ V : P, ⟪b, Va V⟫ ≠ 0 → ∃ k : ℝ, 0 < k ∧
      ∀ᶠ c in 𝓝[≠] (0 : ℝ), ⟪b, R (c • V) T a⟫ ≠ 0 ∧
        ∀ σ ∈ recurrent basis (R (c • V) T), k ≤ singularNorm (rankOne a - σ) / 2 := by
  have hm : ⟪b, Va p₀⟫ = Complex.exp (-2 * ⟪d,d⟫) * ⟪f,g⟫ := by
    rw [hground,hflip,spin.inner_map_map]
    exact displaced_matrix W vac one u d g f sand coh gen hr
  have hw : ⟪b, Va p₀⟫ ≠ 0 := by rw [hm]; exact mul_ne_zero (Complex.exp_ne_zero _) hg
  exact ⟨hm,unbounded_family basis h0 hT hna hnb hba ha hb hw⟩

#print axioms overlap_deriv
#print axioms displaced_matrix
#print axioms mixed_family
end Detector.Instability
