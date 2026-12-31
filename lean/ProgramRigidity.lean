import ControlledFlow

/-! Local freedom to vary a program while holding a fixed data state
versus recurrence of the complete output. Rays are represented by
possibly unnormalised vectors. Near p ≠ 0 they are nonzero. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Autonomy
variable {C H : Type*}
  [NormedAddCommGroup C] [InnerProductSpace ℂ C]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem same_eigenphase (W : H ≃ₗᵢ[ℂ] H) {x y : H} {z w : ℂ}
    (hx : W x = z • x) (hy : W y = w • y) (hne : ⟪x,y⟫ ≠ 0) : w = z := by
  have h := W.inner_map_map x y
  rw [hx,hy,inner_smul_left,inner_smul_right,← mul_assoc] at h
  have h₁ : starRingEnd ℂ z * w = 1 := mul_right_cancel₀ hne (h.trans (one_mul _).symm)
  have hxx : ⟪x,x⟫ ≠ 0 := inner_self_ne_zero.mpr (by rintro rfl; simp at hne)
  have h' := W.inner_map_map x x
  rw [hx,inner_smul_left,inner_smul_right,← mul_assoc] at h'
  have h₂ : starRingEnd ℂ z * z = 1 := mul_right_cancel₀ hxx (h'.trans (one_mul _).symm)
  have hn : starRingEnd ℂ z ≠ 0 := by intro e; simp [e] at h₂
  exact mul_left_cancel₀ hn (h₁.trans h₂.symm)

variable (A : Flow H) (T : ℝ) (J : C →ₗᵢ[ℂ] H) (p : C)

/-- The radius may depend on the direction. Arbitrarily small
nonzero returning settings suffice; no open ball is postulated. -/
def StableProgram : Prop :=
  Returns A T (J p) ∧ ∀ v : C, ∃ᶠ (t : ℝ) in 𝓝[≠] (0:ℝ), Returns A T (J (p + (t:ℂ) • v))

theorem direction (hp : p ≠ 0) {z : ℂ} (h : A.U T (J p) = z • J p)
    (v : C) (hv : ∃ᶠ (t : ℝ) in 𝓝[≠] (0:ℝ), Returns A T (J (p + (t:ℂ) • v))) :
    A.U T (J v) = z • J v := by
  have hc : Continuous (fun t : ℝ => ⟪p,p + (t:ℂ) • v⟫) :=
    continuous_const.inner (continuous_const.add (Complex.continuous_ofReal.smul continuous_const))
  have hn : ⟪p,p + ((0:ℝ):ℂ) • v⟫ ≠ 0 := by
    simpa using (inner_self_ne_zero (𝕜 := ℂ)).mpr hp
  have he := (hc.continuousAt (x := (0:ℝ))).eventually_ne hn
  obtain ⟨t,⟨w,hw⟩,ht,ho⟩ := (hv.and_eventually
    (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds he))).exists
  change t ≠ 0 at ht
  have hphase := same_eigenphase (A.U T) h hw (by rw [J.inner_map_map]; exact ho)
  rw [hphase,map_add,map_smul,map_add,map_smul,h,smul_add,smul_comm z (t:ℂ)] at hw
  exact (smul_right_injective H (Complex.ofReal_ne_zero.mpr ht)) (add_left_cancel hw)

theorem rigidity (hp : p ≠ 0) :
    StableProgram A T J p ↔ ∃ z : ℂ, ∀ v : C, A.U T (J v) = z • J v := by
  constructor
  · rintro ⟨⟨z,h⟩,ht⟩
    exact ⟨z,fun v => direction A T J p hp h v (ht v)⟩
  · rintro ⟨z,h⟩
    exact ⟨⟨z,h p⟩,fun _ => (Eventually.of_forall (fun _ => ⟨z,h _⟩)).frequently⟩

theorem forbidden_direction (hp : p ≠ 0) {z : ℂ} (h : A.U T (J p) = z • J p)
    (v : C) (hv : A.U T (J v) ≠ z • J v) :
    ∀ᶠ (t : ℝ) in 𝓝[≠] (0:ℝ), ¬ Returns A T (J (p + (t:ℂ) • v)) := by
  by_contra hf
  exact hv (direction A T J p hp h v hf)

#print axioms same_eigenphase
#print axioms direction
#print axioms rigidity
#print axioms forbidden_direction
end Detector.Autonomy
