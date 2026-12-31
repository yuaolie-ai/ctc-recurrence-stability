import ResonantBackground

/-!
# Longitudinal dressing and scalar shifts of the energy origin

An arbitrary spin-preserving unitary D conjugates a recurrent background
to another one. A continuous scalar character of unit norm may then be
applied to the whole evolution, including a constant shift of energy.
The interaction-picture operator is insensitive to the common character.
-/

open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Instability.Background

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (B : Background H) (D : H ≃ₗᵢ[ℂ] H)
variable (hs : ∀ x, B.S (D x) = D (B.S x))

/-- Spin-preserving unitary conjugation keeps the two dressed states
exactly resonant, irrespective of the dimension of the other eigenspaces. -/
def dress : Background H where
  T := B.T
  hT := B.hT
  S := B.S
  symmS := B.symmS
  square := B.square
  a := D B.a
  b := D B.b
  na := (D.norm_map B.a).trans B.na
  nb := (D.norm_map B.b).trans B.nb
  up := by rw [hs, B.up]
  down := by rw [hs, B.down, map_neg]
  G t := (D.symm.trans (B.G t)).trans D
  init x := by
    change D (B.G 0 (D.symm x)) = x
    rw [B.init, D.apply_symm_apply]
  law t s x := by
    change D (B.G (t+s) (D.symm x)) = D (B.G t (D.symm (D (B.G s (D.symm x)))))
    rw [D.symm_apply_apply, B.law]
  strong x := D.continuous.comp (B.strong (D.symm x))
  longitudinal t x := by
    change B.S (D (B.G t (D.symm x))) = D (B.G t (D.symm (B.S x)))
    have h : D.symm (B.S x) = B.S (D.symm x) := by
      apply D.injective
      rw [D.apply_symm_apply, ← hs, D.apply_symm_apply]
    rw [hs, B.longitudinal, h]
  cycle := by
    obtain ⟨z, hz⟩ := B.cycle
    refine ⟨z, fun x => ?_⟩
    change D (B.G B.T (D.symm x)) = z • x
    rw [hz, map_smul, D.apply_symm_apply]
  resonant t := by
    obtain ⟨z, hn, ha, hb⟩ := B.resonant t
    refine ⟨z, hn, ?_, ?_⟩
    · change D (B.G t (D.symm (D B.a))) = z • D B.a
      rw [D.symm_apply_apply, ha, map_smul]
    · change D (B.G t (D.symm (D B.b))) = z • D B.b
      rw [D.symm_apply_apply, hb, map_smul]

theorem dress_apply (t : ℝ) (x : H) :
    (B.dress D hs).G t x = D (B.G t (D.symm x)) := rfl

theorem dress_mode (V : transverse B.S) :
    (B.dress D hs).mode V = ⟪D B.b, V.val (D B.a)⟫ := rfl

variable (z : ℝ → ℂ) (hz : Continuous z) (hn : ∀ t, ‖z t‖ = 1)
variable (h0 : z 0 = 1) (hadd : ∀ t s, z (t+s) = z t * z s)

private def phaseUnitary (U : H ≃ₗᵢ[ℂ] H) (w : ℂ) (hw : ‖w‖ = 1) :
    H ≃ₗᵢ[ℂ] H where
  toFun x := w • U x
  invFun x := U.symm (w⁻¹ • x)
  left_inv x := by
    have hne : w ≠ 0 := by intro h; simp [h] at hw
    dsimp only
    rw [inv_smul_smul₀ hne, U.symm_apply_apply]
  right_inv x := by
    have hne : w ≠ 0 := by intro h; simp [h] at hw
    dsimp only
    rw [U.apply_symm_apply, smul_inv_smul₀ hne]
  map_add' x y := by rw [map_add, smul_add]
  map_smul' a x := by rw [map_smul, smul_comm]; rfl
  norm_map' x := by
    change ‖w • U x‖ = ‖x‖
    rw [norm_smul, hw, U.norm_map, one_mul]

/-- A common continuous phase character leaves the spin and the pair fixed. -/
def rephase : Background H where
  T := B.T
  hT := B.hT
  S := B.S
  symmS := B.symmS
  square := B.square
  a := B.a
  b := B.b
  na := B.na
  nb := B.nb
  up := B.up
  down := B.down
  G t := phaseUnitary (B.G t) (z t) (hn t)
  init x := by
    change z 0 • B.G 0 x = x
    rw [h0, one_smul, B.init]
  law t s x := by
    change z (t+s) • B.G (t+s) x = z t • B.G t (z s • B.G s x)
    rw [map_smul, smul_smul, hadd, B.law]
  strong x := hz.smul (B.strong x)
  longitudinal t x := by
    change B.S (z t • B.G t x) = z t • B.G t (B.S x)
    rw [map_smul, B.longitudinal]
  cycle := by
    obtain ⟨w, hw⟩ := B.cycle
    refine ⟨z B.T * w, fun x => ?_⟩
    change z B.T • B.G B.T x = (z B.T * w) • x
    rw [hw, smul_smul]
  resonant t := by
    obtain ⟨w, hnorm, ha, hb⟩ := B.resonant t
    refine ⟨z t * w, by rw [norm_mul, hn, hnorm, one_mul], ?_, ?_⟩
    · change z t • B.G t B.a = (z t * w) • B.a
      rw [ha, smul_smul]
    · change z t • B.G t B.b = (z t * w) • B.b
      rw [hb, smul_smul]

theorem rephase_apply (t : ℝ) (x : H) :
    (B.rephase z hz hn h0 hadd).G t x = z t • B.G t x := rfl

theorem rephase_rotating (V : H →L[ℂ] H) (t : ℝ) (x : H) :
    (B.rephase z hz hn h0 hadd).rotating V t x = B.rotating V t x := by
  apply ((B.rephase z hz hn h0 hadd).G t).injective
  rw [rotating_apply, LinearIsometryEquiv.apply_symm_apply, rephase_apply, rephase_apply,
    map_smul, rotating_apply, LinearIsometryEquiv.apply_symm_apply]

/-- Add a constant energy E. For an energy reduction choose E negative. -/
def energyShift (E : ℝ) : Background H :=
  B.rephase (fun t => Complex.exp (((-t * E : ℝ) : ℂ) * Complex.I))
    (by fun_prop) (by intro t; simp [Complex.norm_exp]) (by simp)
    (by intro t s; simp only [neg_add, add_mul, Complex.ofReal_add, Complex.exp_add])

theorem energyShift_apply (E t : ℝ) (x : H) :
    (B.energyShift E).G t x =
      Complex.exp (((-t * E : ℝ) : ℂ) * Complex.I) • B.G t x := rfl

theorem energyShift_rotating (E : ℝ) (V : H →L[ℂ] H) (t : ℝ) (x : H) :
    (B.energyShift E).rotating V t x = B.rotating V t x := by
  unfold energyShift
  apply rephase_rotating

#print axioms dress
#print axioms dress_apply
#print axioms dress_mode
#print axioms rephase
#print axioms rephase_apply
#print axioms rephase_rotating
#print axioms energyShift
#print axioms energyShift_apply
#print axioms energyShift_rotating

end Detector.Instability.Background
