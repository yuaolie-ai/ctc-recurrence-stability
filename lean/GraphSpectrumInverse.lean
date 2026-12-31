import StoneExistence

/-! The complex spectrum is defined using an everywhere-defined bounded
inverse of the shifted graph. A uniform lower bound on the shifted norm
gives such an inverse by orthogonality, coercivity and graph closedness. -/
open Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000
namespace Detector.Spectral
open Detector.Generator Detector.Stone
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {K : H → H → Prop} {z : ℂ} {c : ℝ}

/-- The equivalence says precisely that the inverse graph of K-z is the
whole graph of B, including existence on every input by taking x = B u
and y = u + z • B u. -/
def spec (K : H → H → Prop) : Set ℂ :=
  {z | ¬ ∃ B : H →L[ℂ] H, ∀ x y, K x y ↔ B (y - z • x) = x}

theorem scale_lower (hk : AdjGraph K) (hu : ∀ y, K 0 y → y = 0)
    (h : ∀ x y, K x y → ‖x‖ = 1 → c ≤ ‖y - z • x‖) (x y : H) (hxy : K x y) :
    c * ‖x‖ ≤ ‖y - z • x‖ := by
  by_cases hx : x = 0
  · subst x
    simp [hu y hxy]
  have he := h _ _ (res_scale hk hxy (‖x‖:ℂ)⁻¹) (norm_smul_inv_norm (𝕜 := ℂ) hx)
  rw [smul_comm z,← smul_sub,norm_smul,norm_inv,Complex.norm_real,norm_norm,
    ← div_eq_inv_mul] at he
  exact (le_div_iff₀ (norm_pos_iff.mpr hx)).mp he

variable [CompleteSpace H]

theorem dense_shift (hk : AdjGraph K) (hc : 0 < c)
    (h : ∀ x y, K x y → c * ‖x‖ ≤ ‖y - z • x‖) :
    Dense {a | ∃ x y, K x y ∧ y - z • x = a} := by
  let M : Submodule ℂ H :=
    { carrier := {a | ∃ x y, K x y ∧ y - z • x = a}
      zero_mem' := by
        refine ⟨0,0,(hk _ _).mpr ?_,by simp⟩
        intro a b _
        simp
      add_mem' := by
        rintro _ _ ⟨x,y,h₁,rfl⟩ ⟨v,w,h₂,rfl⟩
        refine ⟨_,_,res_add hk h₁ h₂,?_⟩
        rw [smul_add]
        abel
      smul_mem' := by
        rintro a _ ⟨x,y,h₁,rfl⟩
        refine ⟨_,_,res_scale hk h₁ a,?_⟩
        rw [smul_sub,smul_comm z a] }
  change Dense (M : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  apply M.orthogonal.eq_bot_iff.mpr
  intro a ha
  have hw : K a (conj z • a) := by
    apply (hk _ _).mpr
    intro x y hxy
    have ho := (Submodule.mem_orthogonal' M a).mp ha _ ⟨x,y,hxy,rfl⟩
    rw [inner_sub_right,inner_smul_right,sub_eq_zero] at ho
    rw [inner_smul_left,starRingEnd_self_apply]
    exact ho
  by_contra hne
  have he := (hk _ _).mp hw _ _ hw
  rw [inner_smul_right,inner_smul_left,starRingEnd_self_apply] at he
  have hr : conj z = z := mul_right_cancel₀ (inner_self_ne_zero.mpr hne) he
  have hh := h _ _ hw
  rw [hr,sub_self,norm_zero] at hh
  exact (not_le.mpr (mul_pos hc (norm_pos_iff.mpr hne))) hh

theorem shift_onto (hk : AdjGraph K) (hc : 0 < c)
    (h : ∀ x y, K x y → c * ‖x‖ ≤ ‖y - z • x‖) (a : H) :
    ∃ x y, K x y ∧ y - z • x = a := by
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp (dense_shift hk hc h a)
  choose u v hv he using hf
  have hseq : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq (c*ε) (mul_pos hc hε)
    refine ⟨N,fun i hi j hj => (mul_lt_mul_left hc).mp ?_⟩
    apply lt_of_le_of_lt _ (hN i hi j hj)
    rw [dist_eq_norm,dist_eq_norm,← he i,← he j]
    apply (h _ _ (res_sub hk (hv i) (hv j))).trans_eq
    rw [smul_sub]
    congr 1
    abel
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hseq
  have hv' : Tendsto v atTop (𝓝 (a + z • b)) := by
    apply (ht.add (hb.const_smul z)).congr'
    exact Eventually.of_forall fun i => (sub_eq_iff_eq_add.mp (he i)).symm
  refine ⟨b,a + z • b,(hk _ _).mpr ?_,add_sub_cancel_right _ _⟩
  intro s t hs
  have eq (i : ℕ) : ⟪u i,t⟫ = ⟪v i,s⟫ := (hk _ _).mp (hv i) _ _ hs
  exact tendsto_nhds_unique
    ((hb.inner tendsto_const_nhds).congr' (Eventually.of_forall eq))
    (hv'.inner tendsto_const_nhds)

theorem bounded_inverse (hk : AdjGraph K) (hc : 0 < c)
    (h : ∀ x y, K x y → c * ‖x‖ ≤ ‖y - z • x‖) :
    ∃ B : H →L[ℂ] H, (∀ x y, K x y ↔ B (y - z • x) = x) ∧ ‖B‖ ≤ c⁻¹ := by
  choose f g hg he using shift_onto hk hc h
  have solve (a x y : H) (hxy : K x y) (ha : y - z • x = a) : f a = x := by
    have hh := h _ _ (res_sub hk (hg a) hxy)
    rw [smul_sub,show g a - y - (z • f a - z • x) =
      (g a - z • f a) - (y - z • x) by abel,he,ha,sub_self,norm_zero] at hh
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hh hc))
  let A : H →ₗ[ℂ] H :=
    { toFun := f
      map_add' := by
        intro a b
        apply solve _ _ _ (res_add hk (hg a) (hg b))
        rw [smul_add,show g a + g b - (z • f a + z • f b) =
          (g a - z • f a) + (g b - z • f b) by abel,he,he]
      map_smul' := by
        intro d a
        rw [RingHom.id_apply]
        apply solve _ _ _ (res_scale hk (hg a) d)
        rw [smul_comm z d,← smul_sub,he] }
  have hb (a : H) : ‖A a‖ ≤ c⁻¹ * ‖a‖ := by
    have hh := h _ _ (hg a)
    rw [he] at hh
    rw [← div_eq_inv_mul,le_div_iff₀ hc,mul_comm]
    exact hh
  let B := A.mkContinuous c⁻¹ hb
  refine ⟨B,?_,B.opNorm_le_bound (inv_nonneg.mpr hc.le) hb⟩
  intro x y
  refine ⟨fun hxy => solve _ _ _ hxy rfl,fun hB => ?_⟩
  change f (y - z • x) = x at hB
  have hh := hg (y - z • x)
  have heq := he (y - z • x)
  rw [hB,sub_left_inj] at heq
  rwa [hB,heq] at hh

#print axioms scale_lower
#print axioms dense_shift
#print axioms shift_onto
#print axioms bounded_inverse
end Detector.Spectral
