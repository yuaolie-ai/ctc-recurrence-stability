import Autonomous42
import ControlledFlow

/-! A physical two-sector switch with a common Fock-space target.
The two settings are orthogonal states of a static program register;
the coupling is fixed once for both choices. -/
open Filter Topology Asymptotics
open scoped ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace Detector.Autonomy.Field
open Detector.Generator Detector.Boson Detector.Boson.Graph Detector.Boson.Smear
open Detector.FieldCuts Detector.Return

abbrev Sys := Joint F

/-- Graph on the direct sum. There is no derivative or cutoff in this definition. -/
def graph (d : Profile) (q : ℕ) (c : ℝ) (x y : Joint Sys) : Prop :=
  hamiltonian d q 0 (x false) (y false) ∧ hamiltonian d q c (x true) (y true)

theorem adjoint (d : Profile) (q : ℕ) (ht : 0 < d.T) (c : ℝ) :
    AdjGraph (graph d q c) := by
  have ha := hamiltonian_adjoint d q ht 0
  have hb := hamiltonian_adjoint d q ht c
  have hzero (k : ℝ) : hamiltonian d q k 0 0 := ⟨0,map_zero _,map_zero _⟩
  intro x y
  constructor
  · intro h v z hv
    rw [inner_split,inner_split y v,(ha _ _).mp h.1 _ _ hv.1,(hb _ _).mp h.2 _ _ hv.2]
  · intro h
    refine ⟨(ha _ _).mpr ?_,(hb _ _).mpr ?_⟩
    · intro v z hv
      have h' := h (pair v 0) (pair z 0) ⟨hv,hzero c⟩
      simpa only [inner_split x,inner_split y,fst,snd,inner_zero_right,add_zero] using h'
    · intro v z hv
      have h' := h (pair 0 v) (pair 0 z) ⟨hzero 0,hv⟩
      simpa only [inner_split x,inner_split y,fst,snd,inner_zero_right,zero_add] using h'

theorem domain (d : Profile) (q : ℕ) (c : ℝ) (x : Joint Sys) :
    (∃ y, graph d q c x y) ↔
      (∃ y, Acts q (x false) y) ∧ (∃ y, Acts q (x true) y) := by
  rw [← hamiltonian_domain d q 0,← hamiltonian_domain d q c]
  constructor
  · rintro ⟨y,hf,ht⟩
    exact ⟨⟨_,hf⟩,⟨_,ht⟩⟩
  · rintro ⟨⟨y,hy⟩,⟨z,hz⟩⟩
    exact ⟨pair y z,hy,hz⟩

def injectOn : Sys →L[ℂ] Joint Sys :=
  FieldCuts.join.comp (ContinuousLinearMap.inr ℂ Sys Sys)

theorem injectOn_isometry (x : Sys) : ‖injectOn x‖ = ‖x‖ := by
  have h := norm_split (pair 0 x)
  simp only [fst,snd,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at h
  change ‖pair 0 x‖ = ‖x‖
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- An orthogonal enlargement (including coherent cross-sector competitors)
does not destroy the two eigenphase witnesses. -/
theorem lift_split {W : ℝ → Sys ≃ₗᵢ[ℂ] Sys}
    {U : ℝ → Joint Sys ≃ₗᵢ[ℂ] Joint Sys} {ψ : Sys} {θ : ℂ}
    (h : SplitPair ψ W) (hθ : θ ≠ 0)
    (hu : ∀ c x, U c (injectOn x) = θ • injectOn (W c x)) :
    SplitPair (injectOn ψ) U := by
  obtain ⟨K,hK⟩ := h
  refine ⟨K,?_⟩
  filter_upwards [hK] with c hc
  obtain ⟨a,b,z,w,ha,hb,ho,he,hf,hn,hr⟩ := hc
  refine ⟨injectOn a,injectOn b,θ*z,θ*w,(injectOn_isometry _).trans ha,
    (injectOn_isometry _).trans hb,?_,?_,?_,fun heq => hn (mul_left_cancel₀ hθ heq),?_⟩
  · change ⟪pair 0 a,pair 0 b⟫ = 0
    rw [inner_split]
    simp only [fst,snd,inner_zero_left,zero_add,ho]
  · rw [hu,he,map_smul,smul_smul]
  · rw [hu,hf,map_smul,smul_smul]
  · rw [← map_smul,← map_add,← map_sub,injectOn_isometry]
    exact hr

variable {T a : ℝ} {q : ℕ} (p : Smear a)

theorem nonreturn (hT : 0 < T) (hq : 0 < q) (ha : 0 < a) (haq : a < T/(4*q)) :
    let d := p.modes hT referenceAxis_unit
    let ψ := (d.field.probe 0 q).e
    let cutoff := ParticleData.Probe.radius (2*d.G*T) (Real.sqrt (T^2*d.weight q))
    0 < cutoff ∧ ∀ c, c ≠ 0 → |c| ≤ cutoff → ∀ z : ℂ, group d q hT c T ψ ≠ z • ψ := by
  let d := p.modes hT referenceAxis_unit
  let ψ := (d.field.probe 0 q).e
  refine ⟨p.radius_positive hT referenceAxis_unit hq ha haq,?_⟩
  intro c hc hs z hz
  obtain ⟨W,hW⟩ := (d.field.particle c q).dyson_unitary hT
  have hn : ∀ w : ℂ, W ψ ≠ w • ψ :=
    (p.obstruction_of_evolution hT hq ha haq hc hs hW).2.2.1
  have he : (-1:ℂ)^q • W ψ = z • ψ := (period_all d q hT c hW ψ).symm.trans hz
  have hp : (-1:ℂ)^q ≠ 0 := by simp
  apply hn (((-1:ℂ)^q)⁻¹ * z)
  rw [← smul_smul,← he,inv_smul_smul₀ hp]

def branch (d : Profile) (q : ℕ) (ht : 0 < d.T) (c : ℝ) : Flow Sys :=
  let h := group_spec d q ht c
  ⟨group d q ht c,h.zero,h.add,h.strong⟩

def apparatus (d : Profile) (q : ℕ) (ht : 0 < d.T) (c : ℝ) : Flow (Joint Sys) :=
  switch (branch d q ht 0) (branch d q ht c)

theorem autonomous (d : Profile) (q : ℕ) (ht : 0 < d.T) (c : ℝ) :
    Autonomous (graph d q c) (apparatus d q ht c).U := by
  let A := apparatus d q ht c
  refine ⟨A.zero,A.add,A.cont,identify A.zero (adjoint d q ht c) ?_⟩
  intro x y h
  have hf := ((group_spec d q ht 0).generator _ _).mp h.1
  have hg := ((group_spec d q ht c).generator _ _).mp h.2
  have hh := ((FieldCuts.join (F := Sys)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (hf.prodMk hg)
  have he : FieldCuts.join ((-Complex.I) • y false,(-Complex.I) • y true) =
      (-Complex.I) • y := by
    apply PiLp.ext
    intro i
    cases i <;> rfl
  rw [← he]
  exact hh

theorem branch_on (d : Profile) (q : ℕ) (ht : 0 < d.T) (c : ℝ) (t : ℝ) (x : Sys) :
    (apparatus d q ht c).U t (injectOn x) = injectOn (group d q ht c t x) := by
  change (switch (branch d q ht 0) (branch d q ht c)).U t (pair 0 x) = _
  rw [switch_apply,map_zero]
  rfl

theorem branch_off (d : Profile) (q : ℕ) (ht : 0 < d.T) (c : ℝ) (t : ℝ) (x : Sys) :
    (apparatus d q ht c).U t (pair x 0) = pair (freeJoint d.T q t x) 0 := by
  unfold apparatus
  rw [switch_apply,map_zero]
  exact congrArg (fun y : Sys => pair y 0) (free_group d q ht t x)

theorem dense_domain (d : Profile) (q : ℕ) (c : ℝ) :
    Dense {x | ∃ y, graph d q c x y} := by
  intro x
  obtain ⟨a,ha,hta⟩ := mem_closure_iff_seq_limit.mp (hamiltonian_dense d q 0 (x false))
  obtain ⟨b,hb,htb⟩ := mem_closure_iff_seq_limit.mp (hamiltonian_dense d q c (x true))
  refine mem_closure_iff_seq_limit.mpr ⟨fun n => pair (a n) (b n),?_,?_⟩
  · intro n
    obtain ⟨y,hy⟩ := ha n
    obtain ⟨z,hz⟩ := hb n
    exact ⟨pair y z,hy,hz⟩
  · have hh := (FieldCuts.join.continuous.tendsto (x false,x true)).comp
      (hta.prodMk_nhds htb)
    change Tendsto (fun n => pair (a n) (b n)) atTop (𝓝 (pair (x false) (x true))) at hh
    rw [pair_split] at hh
    exact hh

theorem unique_group (d : Profile) (q : ℕ) (ht : 0 < d.T) (c : ℝ)
    (V : ℝ → Joint Sys ≃ₗᵢ[ℂ] Joint Sys) (h : Autonomous (graph d q c) V) :
    V = (apparatus d q ht c).U :=
  h.unique (adjoint d q ht c) (dense_domain d q c) (autonomous d q ht c)

/-- Once c has been fixed in the indicated range, both choices use
the very same autonomous group and the very same target input ψ. -/
theorem selected (hT : 0 < T) (hq : 0 < q) (ha : 0 < a) (haq : a < T/(4*q)) :
    let d := p.modes hT referenceAxis_unit
    let ψ := (d.field.probe 0 q).e
    let cutoff := ParticleData.Probe.radius (2*d.G*T) (Real.sqrt (T^2*d.weight q))
    0 < cutoff ∧ ∀ c, c ≠ 0 → |c| ≤ cutoff →
      let A := apparatus d q hT c
      (∀ x, Returns A T (pair x 0)) ∧ ¬ Returns A T (pair 0 ψ) ∧
      ∀ u v : ℂ, v ≠ 0 → ¬ Returns A T (pair (u • ψ) (v • ψ)) := by
  let d := p.modes hT referenceAxis_unit
  let ψ := (d.field.probe 0 q).e
  obtain ⟨hr,hh⟩ := nonreturn p hT hq ha haq
  refine ⟨hr,?_⟩
  intro c hc hs
  have hn : ¬ Returns (branch d q hT c) T ψ := by
    rintro ⟨z,hz⟩
    exact hh c hc hs z hz
  refine ⟨?_,mt (on_return _ _ _ _).mp hn,excludes_on _ _ _ _ hn⟩
  intro x
  apply (off_return _ _ _ _).mpr
  exact ⟨(-1:ℂ)^q,(free_group d q hT T x).trans (freeJoint_closes hT q x)⟩

/-- Full joint distance. In the minimizing set the controller may
change state or correlate with the detector and field. -/
theorem switched_limit (hT : 0 < T) (hq : 0 < q) (ha : 0 < a) (haq : a < T/(4*q))
    {κ : Type*} (b : HilbertBasis κ ℂ (Joint Sys)) :
    let d := p.modes hT referenceAxis_unit
    let ψ := (d.field.probe 0 q).e
    let U := fun c => (apparatus d q hT c).U T
    let D := fun c => singularGap b (pair 0 ψ) (U c)
    D 0 = 0 ∧ (∀ᶠ c in 𝓝[≠] (0:ℝ), (recurrent b (U c)).Nonempty) ∧
      ((fun c => D c - 1/2) =O[𝓝[≠] (0:ℝ)] (fun c => c^2)) ∧
      Tendsto D (𝓝[≠] (0:ℝ)) (𝓝 (1/2:ℝ)) := by
  let d := p.modes hT referenceAxis_unit
  let ψ := (d.field.probe 0 q).e
  let U := fun c => (apparatus d q hT c).U T
  have hn := (d.field.probe 0 q).en
  have hn' : ‖injectOn ψ‖ = 1 := (injectOn_isometry ψ).trans hn
  obtain ⟨W,hW,_,_,hr,_,_⟩ := p.theorem41_and_42 hT hq ha haq
  obtain ⟨β,hβ,ho,hc⟩ := physical_continuation d q hT hq (Real.sqrt_pos.mp hr) hW
  have hp : (-1:ℂ)^q ≠ 0 := by simp
  have h := split_of_branches hT hr hp (branches_of_block hT hr hp hn hβ ho hc)
  have hu (c : ℝ) (x : Sys) : U c (injectOn x) = (-1:ℂ)^q • injectOn (W c x) := by
    exact (branch_on d q hT c T x).trans
      ((congrArg injectOn (period_all d q hT c (hW c) x)).trans (map_smul _ _ _))
  have hgap := theorem42_pair hn' (lift_split h hp hu)
  have he (c : ℝ) : singularGap b (injectOn ψ) (U c) = gap (injectOn ψ) (U c) :=
    congrArg sInf (singular_costs_eq b hn' _)
  have hz (x : Joint Sys) : U 0 x = (-1:ℂ)^q • x := by
    change pair (group d q hT 0 T (x false)) (group d q hT 0 T (x true)) = _
    have hfg (v : Sys) : group d q hT 0 T v = (-1:ℂ)^q • v :=
      (free_group d q hT T v).trans (freeJoint_closes hT q v)
    rw [hfg,hfg,
      ← pair_scale,pair_split]
  have hz' := singular_gap_eq b (U := U 0) (V := LinearIsometryEquiv.refl ℂ (Joint Sys)) hn' hp hz
  refine ⟨hz'.trans (gap_zero hn' (fun _ => rfl)),?_,?_,?_⟩
  · filter_upwards [hgap.1] with c hc'
    obtain ⟨_,σ,hs,hf,_⟩ := hc'
    exact ⟨σ,(recurrent_iff b).mpr ⟨hs,hf⟩⟩
  · change (fun c => singularGap b (injectOn ψ) (U c) - 1/2) =O[𝓝[≠] (0:ℝ)] (fun c => c^2)
    simp only [he]
    exact hgap.2.1
  exact hgap.2.2.congr fun c => (he c).symm

#print axioms adjoint
#print axioms domain
#print axioms autonomous
#print axioms dense_domain
#print axioms unique_group
#print axioms branch_on
#print axioms branch_off
#print axioms nonreturn
#print axioms selected
#print axioms lift_split
#print axioms switched_limit
end Detector.Autonomy.Field
