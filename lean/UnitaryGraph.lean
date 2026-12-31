import Complete42

/-! From the derivative on a graph core to the full generator of a strongly
continuous unitary group. Uniqueness follows from conservation of cross inner products. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Generator
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {U V : ℝ → H ≃ₗᵢ[ℂ] H} {K : H → H → Prop}

def AdjGraph (K : H → H → Prop) : Prop :=
  ∀ x y, K x y ↔ ∀ v z, K v z → ⟪x,z⟫ = ⟪y,v⟫

theorem unit_limit (U : ℝ → H ≃ₗᵢ[ℂ] H) {x : ℕ → H} {y : H}
    (h : Tendsto x atTop (𝓝 y)) :
    TendstoUniformly (fun n t => U t (x n)) (fun t => U t y) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with n hn
  intro t
  rw [(U t).isometry.dist_eq,dist_comm]
  exact hn

theorem strong_of_dense (U : ℝ → H ≃ₗᵢ[ℂ] H) {S : Set H} (hd : Dense S)
    (hc : ∀ x ∈ S, Continuous (fun t => U t x)) (x : H) :
    Continuous (fun t => U t x) := by
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (hd x)
  exact (unit_limit U ht).continuous (Eventually.of_forall fun n => hc _ (hv n))

variable [NormedSpace ℝ H]
structure Autonomous (K : H → H → Prop) (U : ℝ → H ≃ₗᵢ[ℂ] H) : Prop where
  zero : ∀ x, U 0 x = x
  add : ∀ t r x, U (t+r) x = U t (U r x)
  strong : ∀ x, Continuous (fun t => U t x)
  generator : ∀ x y, K x y ↔ HasDerivAt (fun t => U t x) ((-Complex.I) • y) 0

theorem close_derivatives (U : ℝ → H ≃ₗᵢ[ℂ] H) {x y : ℕ → H} {a b : H}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (hd : ∀ n t, HasDerivAt (fun s => U s (x n)) (U t (y n)) t) (t : ℝ) :
    HasDerivAt (fun s => U s a) (U t b) t :=
  hasDerivAt_of_tendstoUniformly (unit_limit U hy)
    (Eventually.of_forall hd) (unit_limit U hx).tendsto_at t

theorem pairing_zero {f g : ℝ → H} {x y : H} {t : ℝ}
    (hf : HasDerivAt f ((-Complex.I) • x) t) (hg : HasDerivAt g ((-Complex.I) • y) t) :
    HasDerivAt (fun s => ⟪f s,g s⟫)
      (Complex.I * (⟪x,g t⟫ - ⟪f t,y⟫)) t := by
  convert hf.inner ℂ hg using 1
  rw [inner_smul_right,inner_smul_left,map_neg,Complex.conj_I]
  ring

theorem identify (hz : ∀ x, U 0 x = x) (hk : AdjGraph K)
    (hd : ∀ x y, K x y → HasDerivAt (fun t => U t x) ((-Complex.I) • y) 0)
    (x y : H) : K x y ↔ HasDerivAt (fun t => U t x) ((-Complex.I) • y) 0 := by
  refine ⟨hd x y,fun h => (hk x y).mpr ?_⟩
  intro v z hv
  have hh := pairing_zero h (hd v z hv)
  simp only [LinearIsometryEquiv.inner_map_map,hz] at hh
  have he := hh.unique (hasDerivAt_const (0:ℝ) ⟪x,v⟫)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left Complex.I_ne_zero)).symm

variable [IsScalarTower ℝ ℂ H]
theorem time_shift (ha : ∀ t r x, U (t+r) x = U t (U r x)) {x y : H}
    (h : HasDerivAt (fun t => U t x) y 0) (t : ℝ) :
    HasDerivAt (fun r => U r x) (U t y) t := by
  let L := (U t : H →L[ℂ] H).restrictScalars ℝ
  have hh := (L.hasFDerivAt.comp_hasDerivAt 0 h).tendsto_slope_zero
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have he : ∀ s, U (t+s) x = L (U s x) := fun s => ha t s x
  have hz : L (U 0 x) = U t x := by rw [← he,add_zero]
  simpa only [Function.comp_apply,zero_add,he,hz] using hh

theorem of_core (J A : H →L[ℂ] H) (hj : DenseRange J) {S : Set H} (hs : Dense S)
    (hk : AdjGraph K) (hg : ∀ x y, K x y ↔ ∃ v, J v = x ∧ A v = y)
    (hz : ∀ x, U 0 x = x) (ha : ∀ t r x, U (t+r) x = U t (U r x))
    (hd : ∀ v ∈ S, HasDerivAt (fun t => U t (J v)) ((-Complex.I) • A v) 0) :
    Autonomous K U := by
  have hall (x y : H) (h : K x y) (t : ℝ) :
      HasDerivAt (fun s => U s x) (U t ((-Complex.I) • y)) t := by
    obtain ⟨v,rfl,rfl⟩ := (hg x y).mp h
    obtain ⟨w,hw,ht⟩ := mem_closure_iff_seq_limit.mp (hs v)
    exact close_derivatives U ((J.continuous.tendsto _).comp ht)
      (((A.continuous.tendsto _).comp ht).const_smul (-Complex.I))
      (fun n => time_shift ha (hd _ (hw n))) t
  refine ⟨hz,ha,strong_of_dense U hj ?_,identify hz hk ?_⟩
  · rintro _ ⟨v,rfl⟩
    exact continuous_iff_continuousAt.mpr fun t =>
      (hall _ (A v) ((hg _ _).mpr ⟨v,rfl,rfl⟩) t).continuousAt
  · intro x y h
    simpa only [hz] using hall x y h 0

namespace Autonomous
variable (h : Autonomous K U)
include h

theorem domain {x y : H} (hx : K x y) (t : ℝ) :
    K (U t x) (U t y) ∧ HasDerivAt (fun s => U s x) ((-Complex.I) • U t y) t := by
  have hd := time_shift h.add ((h.generator _ _).mp hx) t
  rw [map_smul] at hd
  refine ⟨(h.generator _ _).mpr ?_,hd⟩
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [zero_add,h.zero,← h.add,add_comm t] using hd.tendsto_slope_zero

theorem unique (hk : AdjGraph K) (hd : Dense {x | ∃ y, K x y})
    (hV : Autonomous K V) : U = V := by
  have he (x y : H) (hx : K x y) (t : ℝ) : U t x = V t x := by
    let f := fun s => ⟪U s x,V s x⟫
    have hf (s : ℝ) : HasDerivAt f 0 s := by
      obtain ⟨ha,hb⟩ := h.domain hx s
      obtain ⟨hc,hd⟩ := hV.domain hx s
      have hm := (hk _ _).mp ha _ _ hc
      simpa only [hm,sub_self,mul_zero] using pairing_zero hb hd
    have hv := is_const_of_deriv_eq_zero
      (fun s => (hf s).differentiableAt) (fun s => (hf s).deriv) t 0
    dsimp only [f] at hv
    rw [h.zero,hV.zero] at hv
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [norm_sub_sq (𝕜 := ℂ),hv,← norm_sq_eq_re_inner,
      LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
    ring
  funext t
  apply LinearIsometryEquiv.ext
  intro x
  obtain ⟨a,ha,ht⟩ := mem_closure_iff_seq_limit.mp (hd x)
  apply tendsto_nhds_unique (((U t).continuous.tendsto _).comp ht)
  apply (((V t).continuous.tendsto _).comp ht).congr
  intro n
  obtain ⟨y,hy⟩ := ha n
  exact (he _ _ hy t).symm

end Autonomous
#print axioms time_shift
#print axioms close_derivatives
#print axioms identify
#print axioms of_core
#print axioms Autonomous.domain
#print axioms Autonomous.unique
end Detector.Generator
