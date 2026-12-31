import LocalBloch
import CompactTime

/-!
# Joint controller-detector-field ensembles

An ensemble is a square summable family of unnormalised wave functions.
The index and field Hilbert spaces are arbitrary. Tests of the return
residual range over all contractions on the *joint* Hilbert space.
No restriction on initial inter-program coherences or field correlations
is made in the necessary bound.
-/
noncomputable section
namespace Detector.LocalBloch
open FieldCuts
open scoped ComplexInnerProductSpace ComplexConjugate
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {I : Type*} {p s k x y z : ℝ}
abbrev J (F : Type*) := Joint (Joint F)

def X (v : Joint F) := 2 * ⟪v false, v true⟫.re
def Y (v : Joint F) := 2 * ⟪v false, v true⟫.im
def Z (v : Joint F) := ‖v false‖^2 - ‖v true‖^2

theorem spin_ball (v : Joint F) : Ball (‖v‖^2) (X v) (Y v) (Z v) := by
  let w := ⟪v false,v true⟫
  have h := pow_le_pow_left₀ (norm_nonneg w)
    (norm_inner_le_norm (𝕜 := ℂ) (v false) (v true)) 2
  change ‖w‖^2 ≤ _ at h
  rw [Complex.sq_norm,mul_pow] at h
  rw [Ball,X,Y,Z,norm_split v]
  change (2*w.re)^2+(2*w.im)^2+_ ≤ _
  rw [Complex.normSq_apply] at h
  linarith only [h]

structure Reads (ψ : I → J F) (i : Bool) (q a b c : ℝ) : Prop where
  mass : HasSum (fun n => ‖(ψ n) i‖^2) q
  rx : HasSum (fun n => X ((ψ n) i)) a
  ry : HasSum (fun n => Y ((ψ n) i)) b
  rz : HasSum (fun n => Z ((ψ n) i)) c

theorem Reads.ball {ψ : I → J F} {i : Bool} {q a b c : ℝ}
    (h : Reads ψ i q a b c) (hq : 0 ≤ q) : Ball q a b c := by
  have hle : a*a+b*b+c*c ≤ L a b c * q := by
    refine hasSum_le ?_ (((h.rx.mul_left a).add (h.ry.mul_left b)).add (h.rz.mul_left c))
      (h.mass.mul_left (L a b c))
    intro n
    let v := ψ n i
    exact (dot_le a b c (X v) (Y v) (Z v)).trans (mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_left (sq_nonneg ‖v‖)).mpr (spin_ball v)) (Lnn _ _ _))
  have hL : L a b c ≤ q := by
    rcases (Lnn a b c).eq_or_lt with hz|hz
    · exact hz.symm.le.trans hq
    apply le_of_mul_le_mul_left _ hz
    rw [← pow_two,Lsq]
    simpa only [pow_two] using hle
  exact (Real.sqrt_le_left hq).mp hL

def phase (θ : ℝ) : ℂ := Complex.exp (θ*Complex.I)
theorem phase_norm (θ : ℝ) : ‖phase θ‖ = 1 := by simp [phase]
theorem phase_sep (θ : ℝ) : ‖phase θ * phase θ - 1‖ = 2 * |Real.sin θ| := by
  have he : phase θ * phase θ - 1 = phase θ * (phase θ - conj (phase θ)) := by
    rw [mul_sub,mul_comm (phase θ) (conj _),Complex.conj_mul',phase_norm]
    simp
  rw [he,norm_mul,phase_norm,one_mul,Complex.sub_conj,norm_mul]
  simp [phase,Complex.exp_ofReal_mul_I_im,abs_mul]
  rw [← Complex.ofReal_sin,Complex.norm_real,Real.norm_eq_abs]

def W (θ : ℝ) (v : J F) : J F :=
  pair (v false) (pair (conj (phase θ) • v true false) (phase θ • v true true))

theorem W_unit (θ : ℝ) (v : J F) : ‖W θ v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_split,norm_split v]
  simp only [W,snd,fst]
  rw [norm_split (v true),norm_split (pair _ _)]
  simp [norm_smul,phase_norm]

/-- Joint trace-distance tolerance in the dual formulation. -/
def Within (ψ : I → J F) (θ k : ℝ) : Prop :=
  ∀ A : J F →ₗ[ℂ] J F, (∀ v, ‖A v‖ ≤ ‖v‖) →
    |∑' n, (⟪W θ (ψ n),A (W θ (ψ n))⟫.re - ⟪ψ n,A (ψ n)⟫.re)| ≤ 2*k

def test (b : ℂ) : J F →ₗ[ℂ] J F where
  toFun v := pair 0 (pair (b • v true true) (conj b • v true false))
  map_add' x y := by
    apply PiLp.ext; intro i; apply PiLp.ext; intro j
    cases i <;> cases j <;> simp [smul_add]
  map_smul' c v := by
    apply PiLp.ext; intro i; apply PiLp.ext; intro j
    cases i <;> cases j <;> simp [smul_comm b c,smul_comm (conj b) c]

theorem test_le {b : ℂ} (hb : ‖b‖ = 1) (v : J F) : ‖test b v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change ‖pair (0:Joint F) (pair (b • v true true) (conj b • v true false))‖^2 ≤ _
  rw [norm_split,norm_split v,norm_split (v true)]
  simp only [fst,snd,norm_zero]
  rw [norm_split]
  simp only [fst,snd,norm_smul,Complex.norm_conj,hb,one_mul]
  linarith [sq_nonneg ‖v false‖]

theorem test_re (b : ℂ) (v : J F) :
    ⟪v,test b v⟫.re = 2*(b * ⟪v true false,v true true⟫).re := by
  change ⟪v,pair (0:Joint F) (pair (b • v true true) (conj b • v true false))⟫.re = _
  rw [inner_split v,fst,snd,inner_zero_right,zero_add,inner_split (v true),fst,snd,
    inner_smul_right,inner_smul_right,← inner_conj_symm (v true false) (v true true)]
  simp only [Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

private theorem transformed (θ : ℝ) (b : ℂ) (v : J F) :
    ⟪W θ v,test b (W θ v)⟫.re - ⟪v,test b v⟫.re =
    let c := b * (phase θ * phase θ - 1)
    c.re * X (v true) - c.im * Y (v true) := by
  rw [test_re,test_re]
  simp only [W,snd,fst,inner_smul_left,inner_smul_right,starRingEnd_self_apply]
  let w := ⟪v true false,v true true⟫
  have eq : b*(phase θ*(phase θ*w)) = b*(phase θ*phase θ-1)*w + b*w := by ring
  change 2 * (b*(phase θ*(phase θ*w))).re - 2 * (b*w).re =
    (b * (phase θ * phase θ - 1)).re * (2*w.re) - (b * (phase θ * phase θ - 1)).im * (2*w.im)
  rw [eq,Complex.add_re,Complex.mul_re (b * (phase θ * phase θ - 1))]
  ring

private theorem extract (w : ℂ) : ∃ b : ℂ, ‖b‖ = 1 ∧ (b*w).re = ‖w‖ := by
  by_cases h : w = 0
  · exact ⟨1,norm_one,by simp [h]⟩
  refine ⟨conj w / ‖w‖,?_,?_⟩
  · rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_norm,div_self (norm_ne_zero_iff.mpr h)]
  · rw [div_mul_eq_mul_div,Complex.conj_mul']
    have hh := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
    simp [pow_two,hh]

theorem pinching {ψ : I → J F} {θ u v w : ℝ}
    (hr : Reads ψ true p u v w) (ht : Within ψ θ k) :
    |Real.sin θ| * Real.sqrt (u^2+v^2) ≤ k := by
  let z : ℂ := ⟨u,v⟩
  let t := phase θ*phase θ-1
  have hm : ‖z‖ = Real.sqrt (u^2+v^2) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [Complex.sq_norm,Complex.normSq_apply,Real.sq_sqrt (by positivity : 0 ≤ u^2 + v^2)]
    simp [z,pow_two]
  obtain ⟨b,hb,hrot⟩ := extract (t*z)
  let c := b*t
  have hsum : HasSum (fun n => ⟪W θ (ψ n),test b (W θ (ψ n))⟫.re - ⟪ψ n,test b (ψ n)⟫.re)
      (c.re*u-c.im*v) :=
    ((hr.rx.mul_left c.re).sub (hr.ry.mul_left c.im)).congr_fun (fun n => transformed θ b (ψ n))
  have hle := ht _ (test_le hb)
  rw [hsum.tsum_eq] at hle
  rw [← mul_assoc,Complex.mul_re,norm_mul,hm,show ‖t‖ = _ from phase_sep θ] at hrot
  change c.re*u-c.im*v = 2*|Real.sin θ| * Real.sqrt (u^2+v^2) at hrot
  linarith only [hrot,(le_abs_self _).trans hle]

/-- A single program measurement and detector readout, over all fields
and all square summable ensembles, in the longitudinal model. -/
def Attainable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (p θ k x y z : ℝ) : Prop :=
  ∃ (ι : Type) (ψ : ι → J F) (u v w : ℝ),
    Reads ψ false (1-p) (x-u) (y-v) (z-w) ∧ Reads ψ true p u v w ∧ Within ψ θ k

theorem necessary {θ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (h : Attainable F p θ k x y z) :
    Feasible p |Real.sin θ| k x y z := by
  obtain ⟨ι,ψ,u,v,w,hl,hr,ht⟩ := h
  exact ⟨u,v,w,hr.ball hp,hl.ball (sub_nonneg.mpr hp'),pinching hr ht⟩

#print axioms Reads.ball
#print axioms W_unit
#print axioms phase_sep
#print axioms test_le
#print axioms test_re

#print axioms pinching
#print axioms necessary
end Detector.LocalBloch
