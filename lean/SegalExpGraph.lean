import SegalExpGroup
import AffineEvolutionDomain

/-! A finite-particle test characterizes the entire selfadjoint graph of
the displacement generator. This proves uniqueness of the selfadjoint
realization without assuming selfadjointness of the formal Segal field. -/
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace Detector.Boson.Weyl
open Detector.Boson Detector.Shell
open Detector.General.Affine
set_option maxHeartbeats 1500000

variable (k : Coeff Labels)

def weakGraph (x y : F) : Prop :=
  ∀ (m : ℕ) (v : F), P m v = v → ⟪x,segal k v⟫ = ⟪y,v⟫

theorem power_smul {m : ℕ} {x : F} (hx : P m x = x) (z : ℂ) (n : ℕ) :
    power k (z • x) n = z • power k x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [power,ih,gen_smul k (power_core k hx n)]
    rfl

theorem power_segal {m : ℕ} {x : F} (hx : P m x = x) (n : ℕ) :
    power k (segal k x) n = segal k (power k x n) := by
  have h := power_gen k x n
  rw [gen,power_smul k (segal_raise k hx),power,gen] at h
  exact smul_right_injective F (neg_ne_zero.mpr Complex.I_ne_zero) h

theorem weak_rotate {x y : F} (hw : weakGraph k x y)
    {m : ℕ} {v : F} (hv : P m v = v) (t : ℝ) :
    ⟪x,displacement k t (segal k v)⟫ = ⟪y,displacement k t v⟫ := by
  have h := (innerSL ℂ x).hasSum (series k t (segal_raise k hv))
  apply h.unique
  refine ((innerSL ℂ y).hasSum (series k t hv)).congr_fun ?_
  intro n
  change ⟪x,weight t n • power k (segal k v) n⟫ =
    ⟪y,weight t n • power k v n⟫
  rw [power_segal k hv,inner_smul_right,inner_smul_right,hw _ _ (power_core k hv n)]

theorem weak_deriv {x y : F} (hw : weakGraph k x y)
    {m : ℕ} {v : F} (hv : P m v = v) (t : ℝ) :
    HasDerivAt (fun r => ⟪displacement k r x,v⟫)
      (Complex.I * ⟪displacement k t y,v⟫) t := by
  have dr : HasDerivAt (fun r => displacement k (-r) v)
      (Complex.I • displacement k (-t) (segal k v)) t := by
    simpa only [gen,map_neg,map_smul,neg_smul,one_smul,neg_neg] using
      (core_deriv k hv (-t)).scomp t (hasDerivAt_id' t).neg
  simp_rw [pair_flip (autonomous k)]
  simpa only [inner_smul_right,inner_zero_left,add_zero,weak_rotate k hw hv] using
    (hasDerivAt_const t x).inner ℂ dr

theorem generator_iff (x y : F) : generator k x y ↔ weakGraph k x y := by
  refine ⟨fun h _ _ hv => symmetric_graph (autonomous k) h (generator_core k hv),fun ha => ?_⟩
  let U := displacement k
  let Y := fun t => x + ∫ u in (0:ℝ)..t, -Complex.I • U u y
  have hd (t : ℝ) : HasDerivAt Y (-Complex.I • U t y) t := by
    have hc := (disp_strong k y).const_smul (-Complex.I)
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add x
  have weak (v : F) (hv : ∃ m, P m v = v) (t : ℝ) : ⟪U t x - Y t,v⟫ = 0 := by
    obtain ⟨_,hz⟩ := hv
    have de (s : ℝ) : HasDerivAt (fun r => ⟪U r x - Y r,v⟫) 0 s := by
      simp_rw [inner_sub_left]
      have dd := (hd s).inner ℂ (hasDerivAt_const s v)
      simpa only [U,inner_zero_right,zero_add,inner_smul_left,map_neg,Complex.conj_I,
        neg_neg,sub_self] using (weak_deriv k ha hz s).sub dd
    have hc := is_const_of_deriv_eq_zero
      (fun r => (de r).differentiableAt) (fun r => (de r).deriv) t 0
    simpa only [U,Y,disp_zero,intervalIntegral.integral_same,add_zero,sub_self,
      inner_zero_left] using hc
  have he (t : ℝ) : U t x = Y t := by
    obtain ⟨v,hv,hlim⟩ := mem_closure_iff_seq_limit.mp (p_dense (U t x - Y t))
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    refine tendsto_nhds_unique (((innerSL ℂ (U t x - Y t)).continuous.tendsto _).comp hlim) ?_
    exact tendsto_const_nhds.congr (fun n => (weak (v n) (hv n) t).symm)
  change HasDerivAt (fun r => U r x) (-Complex.I • y) 0
  simp_rw [he]
  simpa only [U,disp_zero] using hd 0

theorem weak_autonomous : Detector.Generator.Autonomous (weakGraph k) (displacement k) :=
  ⟨disp_zero k,disp_add k,disp_strong k,fun x y => (generator_iff k x y).symm⟩

theorem weak_selfadjoint : Detector.Generator.AdjGraph (weakGraph k) :=
  selfadjoint (weak_autonomous k)

#print axioms power_smul
#print axioms power_segal
#print axioms weak_rotate
#print axioms weak_deriv
#print axioms generator_iff
#print axioms weak_autonomous
#print axioms weak_selfadjoint
end Detector.Boson.Weyl
