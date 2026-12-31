import WeylModesField

/-! The constant in the completed square is an explicitly convergent
shell sum, including all angular labels. For the radial profile it is
expressed using the shell weights of the detector model. -/
open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
namespace Detector.Boson.Weyl

variable {T : ℝ} (hT : 0 < T)
include hT

theorem S_shells (g : Coeff Shell.Labels) :
    S T g = ∑' n : ℕ, (∑' j : Shell.Index, ‖g (n,j)‖^2) / (2*Real.pi*(n+1:ℝ)/T) := by
  rw [S, (S_sum hT g).summable.tsum_prod]
  apply tsum_congr
  intro n
  change (∑' j : Shell.Index, (T / (2*Real.pi*(n+1:ℝ))) * ‖g (n,j)‖^2) = _
  rw [tsum_mul_left,div_div_eq_mul_div]
  ring

theorem packet_sum (d : Profile) (t : ℝ) :
    HasSum (fun i : ℕ => d.weight (i+1) / (2*Real.pi*(i+1:ℝ)/T))
      (S T (Shell.basis.repr (d.packet t))) := by
  have h := S_sum hT (Shell.basis.repr (d.packet t))
  let f := fun k : Shell.Labels => invFreq T k * ‖Shell.basis.repr (d.packet t) k‖^2
  have hz : ∀ k ∉ Set.range radialIndex, f k = 0 := by
    rintro ⟨i,j⟩ hj
    have hn : j ≠ Shell.pole := fun e => hj ⟨i,by simp [radialIndex,e]⟩
    simp [f,Profile.packet_coordinates,hn]
  apply ((ri_injective.hasSum_iff hz).mpr h).congr_fun
  intro i
  simp only [Function.comp_apply,f,radialIndex,Profile.packet_coordinates,if_true,
    Profile.norm_z,Profile.weight,invFreq]
  rw [div_div_eq_mul_div]
  ring

/-- Graph of the one-particle frequency multiplier h. -/
def oneGraph (T : ℝ) (x y : Coeff Shell.Labels) : Prop :=
  ∀ i : Shell.Labels, y i = ((2*Real.pi*(i.1+1:ℝ)/T:ℝ):ℂ) * x i

def inverseH (g : Coeff Shell.Labels) : Coeff Shell.Labels :=
  -Complex.I • k hT g

theorem inverseH_apply (g : Coeff Shell.Labels) (i : Shell.Labels) :
    inverseH hT g i = (invFreq T i:ℂ) * g i := by
  simp only [inverseH,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,k_apply]
  rw [← mul_assoc,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]

theorem inverseH_spec (g : Coeff Shell.Labels) : oneGraph T (inverseH hT g) g := by
  intro i
  rw [inverseH_apply,← mul_assoc,← Complex.ofReal_mul,invFreq,
    div_mul_div_cancel₀ hT.ne',div_self (by positivity),Complex.ofReal_one,one_mul]

theorem inverseH_unique {x y : Coeff Shell.Labels} (h : oneGraph T x y) :
    x = inverseH hT y := by
  apply lp.ext
  funext i
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
    (show (2*Real.pi*(i.1+1:ℝ)/T:ℝ) ≠ 0 by positivity))
  exact (h i).symm.trans (inverseH_spec hT y i)

theorem k_inverseH (g : Coeff Shell.Labels) : k hT g = Complex.I • inverseH hT g := by
  rw [inverseH,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]

theorem shift_pairing (g : Coeff Shell.Labels) :
    ⟪g,inverseH hT g⟫ = (S T g : ℂ) := by
  rw [inverseH,inner_smul_right,k_pairing,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]

#print axioms inverseH_apply
#print axioms inverseH_spec
#print axioms inverseH_unique
#print axioms k_inverseH
#print axioms shift_pairing

open Smear

theorem smear_positive {a : ℝ} (p : Smear a) {u : Space} (hu : ‖u‖ = 1)
    {q : ℕ} (hq : 0 < q) (ha : 0 < a) (haq : a < T/(4*q)) (t : ℝ) :
    0 < S T (Shell.basis.repr ((p.modes hT hu).packet t)) := by
  let Y := fun x : Space => inner (𝕜 := ℝ) x u
  have hb : 0 < (p.modes hT hu).weight q :=
    (radial_shell (b := (p.modes hT hu).weight) p.law (fun x => 2*Real.pi*q*Y x/T)
      (by fun_prop) hT hq ha haq (phase_bound p.law Y hT (p.support u hu))
      (radial_weight p.law Y (p.regular hT u hu) q)).1
  apply S_pos hT
  intro hz
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have he := congrArg (fun v : Coeff Shell.Labels => v (radialIndex i)) hz
  simp only [Profile.packet_coordinates,radialIndex,if_true,lp.coeFn_zero,Pi.zero_apply] at he
  rw [Profile.weight,← Profile.norm_z _ i t,he,norm_zero] at hb
  norm_num at hb

#print axioms S_shells
#print axioms packet_sum
#print axioms smear_positive
end Detector.Boson.Weyl
