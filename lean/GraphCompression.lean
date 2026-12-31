import FreeGraph
import GraphField

/-! Compression of the graph interaction on the *entire* resonant eigenspace.
The excited part of this eigenspace is the vacuum. The ground part contains
all partitions with free field energy q, but its only coupling to the vacuum
is the selected one-quantum wave packet. -/
open Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate Classical
noncomputable section
namespace Detector.Boson.Graph

open FieldCuts

private def bare : Joint F := pair 0 vacuum
private def emitted (d : Profile) (j : ℕ) : Joint F := pair (d.vec j) 0

private theorem energy_pos {a : Occ Shell.Labels} (h : a ≠ 0) : 0 < energy a := by
  apply lt_of_lt_of_le _ (number_le_energy a)
  obtain ⟨k,hk⟩ := Finsupp.support_nonempty_iff.mpr h
  unfold number Finsupp.sum
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨k,hk,Nat.pos_of_ne_zero
    (Finsupp.mem_support_iff.mp hk)⟩

private theorem ground_shell (q : ℕ) (v : Joint F) :
    shellP q v true = ⟪bare,v⟫ • (vacuum : F) := by
  have hi : ⟪bare,v⟫ = v true 0 := by
    rw [inner_split,bare,fst,snd,inner_zero_left,zero_add,vacuum,ket_inner]
  apply lp.ext
  funext a
  rw [shellP_apply, hi,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,vacuum]
  by_cases h : a = 0
  · subst a
    simp [detune,energy,ket_self]
  · have hn : detune q true a ≠ 0 := by
      have ho := energy_pos h
      simp only [detune,if_true]
      omega
    rw [if_neg hn,ket_other h,mul_zero]

private theorem bare_support (q : ℕ) : shellP q bare = bare := by
  apply PiLp.ext
  intro i
  cases i
  · apply lp.ext
    funext a
    rw [shellP_apply]
    simp [bare]
  · rw [ground_shell]
    have hi : ⟪bare,bare⟫ = 1 := by
      rw [inner_split,bare,fst,snd,inner_zero_left,zero_add,vacuum,ket_inner,ket_self]
    rw [hi,one_smul]
    rfl

private theorem emit_select (d : Profile) (q j : ℕ) :
    shellP q (emitted d j) = if j = q then emitted d j else 0 := by
  by_cases hj : j = 0
  · subst j
    have hz : emitted d 0 = 0 := by
      apply PiLp.ext
      intro i
      cases i <;> simp [emitted,Profile.vec_zero]
    simp [hz]
  let a₀ := Finsupp.single (radialIndex (j-1)) (1 : ℕ)
  have he : energy a₀ = j := by
    unfold energy a₀
    rw [Finsupp.sum_single_index (by simp)]
    simp only [radialIndex,mul_one]
    omega
  apply PiLp.ext
  intro i
  apply lp.ext
  funext a
  rw [shellP_apply]
  cases i
  · by_cases ha : a = a₀
    · subst a
      have hdet : detune q false a₀ = 0 ↔ j = q := by
        simp [detune,he,sub_eq_zero]
      by_cases ht : j = q
      · rw [if_pos ht,if_pos (hdet.mpr ht)]
      · rw [if_neg ht,if_neg (mt hdet.mp ht)]
        rfl
    · have hz : emitted d j false a = 0 := by
        change (d.amp j • ket a₀) a = 0
        rw [lp.coeFn_smul,Pi.smul_apply,ket_other ha,smul_zero]
      rw [hz]
      split_ifs <;> first | rfl | exact hz.symm
  · split_ifs <;> rfl

set_option synthInstance.maxHeartbeats 140000 in
private theorem emit_sum (d : Profile) (q : ℕ) :
    shellP q (pair (d.field.B 0 d.field.vacuum) 0) = emitted d q := by
  let L : F →L[ℂ] Joint F := join.comp (ContinuousLinearMap.inl ℂ F F)
  have hs : HasSum (fun n => d.vec n) (d.field.B 0 d.field.vacuum) := by
    have hh := d.field.spectrum 0
    simpa only [harmonic, Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_smul] using hh
  have hl : HasSum (fun n => shellP q (emitted d n))
      (shellP q (pair (d.field.B 0 d.field.vacuum) 0)) := ((shellP q).comp L).hasSum hs
  apply hl.unique
  convert hasSum_ite_eq q (emitted d q) using 1
  funext n
  rw [emit_select]
  split_ifs with h
  · rw [h]
  · rfl

private theorem c_symm (d : Profile) (M : ℕ) (x y : F) :
    ⟪x,d.field.C M 0 y⟫ = ⟪d.field.C M 0 x,y⟫ := by
  rw [d.field.compress,d.field.compress,d.field.symmetric,← d.field.symmetric M _ y]
  exact d.field.fieldSymm M 0 _ _ (by rw [d.field.nested,min_self])
    (by rw [d.field.nested,min_self])

private theorem cut_false (d : Profile) (q M : ℕ) (v : Joint F) :
    Vcut d q M v false = d.field.C M 0 (v true) := by
  change Complex.I • (FieldCuts.phase d.T 1 (-(q:ℤ)) 0 • d.field.C M 0 (v true)) = _
  simp [smul_smul,FieldCuts.phase,harmonic]

private theorem cut_true (d : Profile) (q M : ℕ) (v : Joint F) :
    Vcut d q M v true = d.field.C M 0 (v false) := by
  change Complex.I • (FieldCuts.phase d.T 1 q 0 • d.field.C M 0 (v false)) = _
  simp [smul_smul,FieldCuts.phase,harmonic]

private theorem cut_symm (d : Profile) (q M : ℕ) (v w : Joint F) :
    ⟪v,Vcut d q M w⟫ = ⟪Vcut d q M v,w⟫ := by
  rw [inner_split,inner_split,cut_false,cut_true,cut_false,cut_true,
    c_symm,c_symm,add_comm]

private theorem cut_emit (d : Profile) (q : ℕ) :
    shellP q (Vcut d q (q+1) bare) = emitted d q := by
  rw [← emit_sum d q]
  congr 1
  apply PiLp.ext
  intro i
  cases i
  · rw [cut_false]
    change d.field.C (q+1) 0 d.field.vacuum = d.field.B 0 d.field.vacuum
    have hm {m M : ℕ} (x : F) (hx : d.field.P m x = x) (hl : m ≤ M) :
        d.field.P M x = x := by
      calc
        _ = d.field.P M (d.field.P m x) := congrArg _ hx.symm
        _ = _ := by rw [d.field.nested,min_eq_right hl,hx]
    rw [d.field.compress,hm _ d.field.vac0 (Nat.zero_le _)]
    exact hm _ (d.field.raise 0 0 _ d.field.vac0) (by omega)
  · rw [cut_true,bare,fst,snd,map_zero]

private theorem cut_compression (d : Profile) (q : ℕ) (x : Joint F) :
    shellP q (Vcut d q (q+1) (shellP q x)) =
    ⟪emitted d q,x⟫ • bare + ⟪bare,x⟫ • emitted d q := by
  apply PiLp.ext
  intro i
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
  cases i
  · have hz : bare false = 0 := rfl
    rw [hz,smul_zero,zero_add]
    have he : Vcut d q (q+1) (shellP q x) false =
        (⟪bare,x⟫ • Vcut d q (q+1) bare : Joint F) false := by
      rw [PiLp.smul_apply,cut_false,cut_false,ground_shell,map_smul]
      rfl
    rw [← cut_emit d q, ← PiLp.smul_apply, ← map_smul]
    apply lp.ext
    funext a
    rw [shellP_apply,shellP_apply,he]
  · have hz : emitted d q true = 0 := rfl
    rw [hz,smul_zero,add_zero,ground_shell,cut_symm, shellP_symmetric,cut_emit]
    rfl

set_option synthInstance.maxHeartbeats 140000 in
private theorem graph_core (d : Profile) (q : ℕ)
    (A : Joint F →L[ℂ] Joint F)
    (hA : ∀ x, Tendsto (fun m => Vcut d q m (graphJ q x)) atTop (𝓝 (A x)))
    (x : Joint F) : A (shellP q x) = Vcut d q (q+1) (shellP q x) := by
  have hj : graphJ q (shellP q x) = shellP q x := by
    rw [graphJ,ContinuousLinearMap.add_apply,shellP_idem,invD_shellP,add_zero]
  have hh (m : ℕ) (hm : q+1 ≤ m) :
      Vcut d q m (shellP q x) =
      Complex.I • (d.field.particle 1 q).G 0 (shellP q x) := by
    let D := d.field.particle 1 q
    have hx : D.P q (shellP q x) = shellP q x := shellP_core d q x
    change Complex.I • D.C m 0 (shellP q x) = _
    rw [D.compress,D.proj_mono (by omega : q ≤ m) hx,
      D.proj_mono hm (D.raise q 0 _ hx)]
  apply tendsto_nhds_unique_of_eventuallyEq (hA _) tendsto_const_nhds
  filter_upwards [eventually_ge_atTop (q+1)] with m hm
  rw [hj,hh m hm,hh _ le_rfl]

private theorem emit_norm (d : Profile) (q : ℕ) :
    ‖emitted d q‖ = Real.sqrt (d.weight q) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  have hnn : 0 ≤ d.weight q := sq_nonneg _
  rw [norm_split,emitted,fst,snd,norm_zero,zero_pow (by decide : 2 ≠ 0),
    add_zero,Real.sq_sqrt hnn,d.vec_norm]
  rfl

private theorem emit_orth (d : Profile) (q : ℕ) : ⟪bare,emitted d q⟫ = 0 := by
  rw [inner_split,bare,emitted,fst,fst,snd,snd,inner_zero_left,inner_zero_right,zero_add]

theorem compression (d : Profile) (q : ℕ) (_hq : 0 < q) (hw : 0 < d.weight q)
    (A : Joint F →L[ℂ] Joint F)
    (hA : ∀ x, Tendsto (fun m => Vcut d q m (graphJ q x)) atTop (𝓝 (A x))) :
    let α := (d.field.probe 0 q).e
    ∃ β : Joint F, ‖β‖ = 1 ∧ ⟪α,β⟫ = 0 ∧ shellP q α = α ∧ shellP q β = β ∧
      ∀ v, shellP q (A (shellP q v)) = Detector.Resonant.block (Real.sqrt (d.weight q)) α β v := by
  let r := Real.sqrt (d.weight q)
  let β := (r:ℂ)⁻¹ • emitted d q
  have hr : 0 < r := Real.sqrt_pos_of_pos hw
  have hn : ‖β‖ = 1 := by
    unfold β
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hr,emit_norm]
    exact inv_mul_cancel₀ hr.ne'
  have ht : ⟪bare,β⟫ = 0 := by
    unfold β
    rw [inner_smul_right,emit_orth,mul_zero]
  have hep : shellP q β = β := by
    unfold β
    rw [map_smul,emit_select,if_pos rfl]
  have he : emitted d q = (r:ℂ) • β := (smul_inv_smul₀
    (Complex.ofReal_ne_zero.mpr hr.ne') _).symm
  refine ⟨β,hn,ht,bare_support q,hep,?_⟩
  intro v
  change shellP q (A (shellP q v)) = Detector.Resonant.block r bare β v
  rw [graph_core d q A hA,cut_compression,Detector.Resonant.block_apply,he,
    inner_smul_left,Complex.conj_ofReal,smul_add,mul_smul,smul_comm ⟪bare,v⟫]

#print axioms compression

end Detector.Boson.Graph
end
