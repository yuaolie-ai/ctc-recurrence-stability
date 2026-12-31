import BlockPreparation

/-! Simultaneous weak operator limits along any ultrafilter. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
namespace Detector.Marginal
open Detector.Return
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ψ : H} {ρ τ : H →L[ℂ] H} {p d : ℝ} {V U : H ≃ₗᵢ[ℂ] H}

omit [CompleteSpace H] in
theorem normal_contract (hρ : NormalState ρ) (x : H) : ‖ρ x‖ ≤ ‖x‖ := by
  obtain ⟨_,ι,_,p,e,hp,ht,he,hv⟩ := hρ
  have hs := ht.mul_right ‖x‖
  rw [one_mul] at hs
  apply (hv x).norm_le_of_bounded hs
  intro i
  rw [norm_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp i),he,mul_one]
  exact mul_le_mul_of_nonneg_left (by simpa [he] using norm_inner_le_norm (𝕜 := ℂ) (e i) x) (hp i)

theorem normal_limit (L : Ultrafilter ℕ) {A : ℕ → H →L[ℂ] H}
    (ha : ∀ n, NormalState (A n)) :
    ∃ B : H →L[ℂ] H, (∀ x y, Tendsto (fun n => ⟪A n x,y⟫) L (𝓝 ⟪B x,y⟫)) ∧
      (∀ x y, ⟪B x,y⟫ = ⟪x,B y⟫) := by
  have aux (x y : H) : ∃ z : ℂ, ‖z‖ ≤ ‖x‖ * ‖y‖ ∧
      Tendsto (fun n => ⟪A n x,y⟫) L (𝓝 z) := by
    let f := fun n => ⟪A n x,y⟫
    have hs := isCompact_closedBall (0:ℂ) (‖x‖ * ‖y‖)
    obtain ⟨z,hz,hl⟩ := isCompact_iff_ultrafilter_le_nhds.mp hs (L.map f) (by
      rw [Ultrafilter.coe_map,le_principal_iff,Filter.mem_map]
      apply Filter.Eventually.of_forall
      intro n
      change f n ∈ Metric.closedBall (0:ℂ) _
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (normal_contract (ha n) x) (norm_nonneg y)))
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    exact ⟨z,hz,hl⟩
  choose f hf ht using aux
  have vect (x : H) : ∃ z : H, ‖z‖ ≤ ‖x‖ ∧ ∀ y, ⟪z,y⟫ = f x y := by
    let g : H →ₗ[ℂ] ℂ :=
      { toFun := f x
        map_add' := by
          intro y z
          apply tendsto_nhds_unique (ht x (y+z))
          simpa only [inner_add_right] using (ht x y).add (ht x z)
        map_smul' := by
          intro c y
          apply tendsto_nhds_unique (ht x (c • y))
          simpa only [inner_smul_right, RingHom.id_apply, smul_eq_mul] using
            (ht x y).const_mul c }
    let G := g.mkContinuous ‖x‖ (hf x)
    refine ⟨(InnerProductSpace.toDual ℂ H).symm G,?_,?_⟩
    · rw [LinearIsometryEquiv.norm_map]
      exact G.opNorm_le_bound (norm_nonneg _) (hf x)
    · intro y
      rw [InnerProductSpace.toDual_symm_apply]
      rfl
  choose B hb he using vect
  have hm (x y : H) : Tendsto (fun n => ⟪A n x,y⟫) L (𝓝 ⟪B x,y⟫) := by
    rw [he]
    exact ht x y
  let D : H →ₗ[ℂ] H :=
    { toFun := B
      map_add' := by
        intro x y
        apply ext_inner_right ℂ
        intro z
        rw [inner_add_left]
        apply tendsto_nhds_unique (hm (x+y) z)
        simpa only [map_add,inner_add_left] using (hm x z).add (hm y z)
      map_smul' := by
        intro c x
        apply ext_inner_right ℂ
        intro z
        rw [inner_smul_left]
        apply tendsto_nhds_unique (hm (c • x) z)
        simpa only [map_smul,inner_smul_left,RingHom.id_apply] using
          (hm x z).const_mul (starRingEnd ℂ c) }
  refine ⟨D.mkContinuous 1 (fun x => by rw [one_mul]; exact hb x),hm,?_⟩
  intro x y
  change ⟪B x,y⟫ = ⟪x,B y⟫
  apply tendsto_nhds_unique (hm x y)
  have hr : Tendsto (fun n => (starRingEnd ℂ) ⟪A n y,x⟫) L
      (𝓝 ((starRingEnd ℂ) ⟪B y,x⟫)) := (hm y x).star
  simp only [inner_conj_symm] at hr
  exact hr.congr' (Filter.Eventually.of_forall fun n => ((ha n).1 x y).symm)

#print axioms normal_limit
end Detector.Marginal
