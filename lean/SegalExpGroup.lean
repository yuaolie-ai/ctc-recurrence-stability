import SegalExp
import UnitaryGraph

/-! Strong continuity, composition, and the generator of the concrete
one-parameter displacement group. -/
open Filter Topology
noncomputable section
namespace Detector.Boson.Weyl
open Detector.Boson Detector.Shell
open scoped ComplexInnerProductSpace
set_option maxHeartbeats 1500000

theorem disp_zero (k : Coeff Labels) (x : F) : displacement k 0 x = x :=
  (data k).at_zero (displacement_spec k 0) x

private theorem cut_dist (k : Coeff Labels) (m : ℕ) (t s : ℝ) (x y : F) :
    let D := data k
    ‖D.cut_evo m (t+s) x - D.cut_evo m t y‖ = ‖D.cut_evo m s x - y‖ := by
  let D := data k
  let f := fun u => D.cut_evo m (u+s) x - D.cut_evo m u y
  have df (u : ℝ) : HasDerivAt f (D.C m (u+s) (f u)) u := by
    have hx : HasDerivAt (fun v => D.cut_evo m (v+s) x)
        (D.C m (u+s) (D.cut_evo m (u+s) x)) u := by
      have h := (D.cut_deriv m x (u+s)).scomp u ((hasDerivAt_id' u).add_const s)
      simpa only [one_smul] using h
    dsimp only [f]
    rw [map_sub]
    exact hx.sub (D.cut_deriv m y u)
  have h := skew_norm_all (fun u => D.C m (u+s))
    (fun u => D.compressed_skew m (u+s)) f df t
  simpa only [f,zero_add,D.cut_zero] using h

theorem disp_add (k : Coeff Labels) (t s : ℝ) (x : F) :
    displacement k (t+s) x = displacement k t (displacement k s x) := by
  have ht (a : ℝ) (v : F) := (data k).cut_tendsto (displacement_spec k a) v
  have hl := ((ht (t+s) x).sub (ht t (displacement k s x))).norm
  have hr := ((ht s x).sub (tendsto_const_nhds (x := displacement k s x))).norm
  have h := tendsto_nhds_unique (hl.congr (fun m => cut_dist k m t s x _)) hr
  simpa only [sub_self,norm_zero,norm_eq_zero,sub_eq_zero] using h

theorem power_gen (k : Coeff Labels) (x : F) (n : ℕ) :
    power k (gen k x) n = power k x (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (gen k) ih

theorem core_deriv (k : Coeff Labels) {m : ℕ} {x : F} (hx : P m x = x) (t : ℝ) :
    HasDerivAt (fun s => displacement k s x) (displacement k t (gen k x)) t := by
  let r := |t|+1
  have hr : 0 < r := by unfold r; positivity
  have hsum := absolute k r (gen_core k hx)
  have ht : t ∈ Set.Ioo (t-1) (t+1) := ⟨by linarith,by linarith⟩
  have hd (n : ℕ) (s : ℝ) (_ : s ∈ Set.Ioo (t-1) (t+1)) :
      HasDerivAt (fun u => weight u (n+1) • power k x (n+1)) (weight s n • power k (gen k x) n) s := by
    rw [power_gen]
    simpa only [sub_zero] using (weight_deriv 0 s n).smul_const (power k x (n+1))
  have hle (n : ℕ) (s : ℝ) (hs : s ∈ Set.Ioo (t-1) (t+1)) :
      ‖weight s n • power k (gen k x) n‖ ≤ ‖weight r n • power k (gen k x) n‖ := by
    have he : |s| ≤ r := by
      unfold r
      rw [abs_le]
      constructor
      · linarith [hs.1, neg_le_abs t]
      · linarith [hs.2, le_abs_self t]
    simp only [norm_smul,weight,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hr]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) he n) (norm_nonneg _)) (norm_nonneg _)
  have hd' := hasDerivAt_tsum_of_isPreconnected
    (g := fun n u => weight u (n+1) • power k x (n+1))
    (g' := fun n s => weight s n • power k (gen k x) n)
    hsum isOpen_Ioo isPreconnected_Ioo hd hle ht
    ((summable_nat_add_iff 1).mpr (series k t hx).summable) ht
  rw [(series k t (gen_core k hx)).tsum_eq] at hd'
  refine (hd'.const_add x).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  have h := (series k u hx).summable.tsum_eq_zero_add
  rw [(series k u hx).tsum_eq] at h
  simpa only [show weight u 0 = 1 by simp [weight],show power k x 0 = x from rfl,one_smul] using h

theorem disp_strong (k : Coeff Labels) (x : F) :
    Continuous (fun t => displacement k t x) := by
  apply Detector.Generator.strong_of_dense (displacement k) p_dense _ x
  rintro v ⟨m,hv⟩
  exact continuous_iff_continuousAt.mpr fun t => (core_deriv k hv t).continuousAt

def generator (k : Coeff Labels) (x y : F) :=
  HasDerivAt (fun t => displacement k t x) (-Complex.I • y) 0

theorem autonomous (k : Coeff Labels) :
    Detector.Generator.Autonomous (generator k) (displacement k) :=
  ⟨disp_zero k,disp_add k,disp_strong k,fun _ _ => Iff.rfl⟩

theorem generator_core (k : Coeff Labels) {m : ℕ} {x : F} (hx : P m x = x) :
    generator k x (segal k x) := by
  simpa only [disp_zero] using core_deriv k hx 0

#print axioms disp_zero
#print axioms disp_add
#print axioms power_gen
#print axioms core_deriv
#print axioms disp_strong
#print axioms autonomous
#print axioms generator_core
end Detector.Boson.Weyl
