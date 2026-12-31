import StoneResolventDense

/-! Strong closedness of the graph upgrades density of the shifted range
to surjectivity. The inverse and its graph companion are bounded operators. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
namespace Detector.Stone
open Detector.Generator
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {K : H → H → Prop} {x y v w : H}

theorem res_distance (hk : AdjGraph K) (h : K x y) (h' : K v w) (r : ℝ) :
    dist x v ≤ dist (x + ((r:ℂ)*Complex.I) • y) (v + ((r:ℂ)*Complex.I) • w) := by
  rw [dist_eq_norm,dist_eq_norm]
  apply (res_contract hk (res_sub hk h h') r).trans_eq
  rw [smul_sub]
  congr 1
  abel

theorem res_first_unique (hk : AdjGraph K) (h : K x y) (h' : K v w)
    (r : ℝ) (he : x + ((r:ℂ)*Complex.I) • y = v + ((r:ℂ)*Complex.I) • w) :
    x = v := by
  have hh := res_distance hk h h' r
  rw [he,dist_self] at hh
  exact dist_le_zero.mp hh

variable [CompleteSpace H]

theorem res_exists (hk : AdjGraph K) (hu : ∀ y, K 0 y → y = 0)
    (r : ℝ) (hr : r ≠ 0) (a : H) :
    ∃ x y, K x y ∧ x + ((r:ℂ)*Complex.I) • y = a := by
  let c : ℂ := (r:ℂ)*Complex.I
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) Complex.I_ne_zero
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp (shift_dense hk hu r a)
  choose u v hv he using hz
  have hcau : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq ε hε
    refine ⟨N,fun i hi j hj => ?_⟩
    have hh := res_distance hk (hv i) (hv j) r
    rw [he i,he j] at hh
    exact hh.trans_lt (hN i hi j hj)
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hcau
  have inv (i : ℕ) : c⁻¹ • (z i - u i) = v i := by
    rw [← he i,add_sub_cancel_left]
    exact inv_smul_smul₀ hc _
  have hv' : Tendsto v atTop (𝓝 (c⁻¹ • (a-b))) :=
    ((ht.sub hb).const_smul c⁻¹).congr' (Eventually.of_forall inv)
  refine ⟨b,c⁻¹ • (a-b),(hk _ _).mpr ?_,?_⟩
  · intro s t hs
    have eq (i : ℕ) : ⟪u i,t⟫ = ⟪v i,s⟫ := (hk _ _).mp (hv i) _ _ hs
    exact tendsto_nhds_unique
      ((hb.inner tendsto_const_nhds).congr' (Eventually.of_forall eq))
      (hv'.inner tendsto_const_nhds)
  · change b + c • (c⁻¹ • (a-b)) = a
    rw [smul_inv_smul₀ hc]
    abel

theorem resolvent (hk : AdjGraph K) (hu : ∀ y, K 0 y → y = 0) (r : ℝ) (hr : r ≠ 0) :
    ∃ R B : H →L[ℂ] H, (∀ x, K (R x) (B x)) ∧
      (∀ x, R x + ((r:ℂ)*Complex.I) • B x = x) ∧ (∀ x, ‖R x‖ ≤ ‖x‖) := by
  let c : ℂ := (r:ℂ)*Complex.I
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) Complex.I_ne_zero
  choose f g hg he using res_exists hk hu r hr
  have hb (x : H) : ‖f x‖ ≤ ‖x‖ := (res_contract hk (hg x) r).trans_eq
    (congrArg norm (he x))
  let A : H →ₗ[ℂ] H :=
    { toFun := f
      map_add' := by
        intro x y
        apply res_first_unique hk (hg (x+y)) (res_add hk (hg x) (hg y)) r
        rw [he,smul_add]
        calc
          x+y = (f x + c • g x) + (f y + c • g y) := congrArg₂ (· + ·) (he x).symm (he y).symm
          _ = f x + f y + (c • g x + c • g y) := by abel
      map_smul' := by
        intro z x
        rw [RingHom.id_apply]
        apply res_first_unique hk (hg (z • x)) (res_scale hk (hg x) z) r
        rw [he,smul_comm _ z,← smul_add,he] }
  let R := A.mkContinuous 1 (fun x => by rw [one_mul]; exact hb x)
  let B := c⁻¹ • (ContinuousLinearMap.id ℂ H - R)
  have hB (x : H) : B x = g x := by
    change c⁻¹ • (x - f x) = g x
    have hh : x - f x = c • g x := by
      exact sub_eq_iff_eq_add.mpr ((he x).symm.trans (add_comm _ _))
    rw [hh,inv_smul_smul₀ hc]
  refine ⟨R,B,?_,?_,hb⟩
  · intro x
    rw [hB]
    exact hg x
  · intro x
    rw [hB]
    exact he x

#print axioms res_exists
#print axioms resolvent
end Detector.Stone
